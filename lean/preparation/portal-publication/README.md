# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Non-diagonalizability of Razafimahatratra’s Cayley digraphs

## Original statement

    For an odd prime power $q$, let $G_q=\operatorname{SL}_2(\mathbb F_q)/\{\pm I\}$, and let $h$ be the class in $G_q$ of the matrix $\begin{pmatrix}1&1\\0&1\end{pmatrix}$. Let $C_q$ be the set of all pairs of the forms $(x,x^{-1})$, $(x,x^2)$ and $(x^{-2},x^{-1})$, where $x$ ranges over the conjugates of $h$ in $G_q$.
    
    Let $\Gamma_q$ be the Cayley digraph on $G_q\times G_q$ with an arc from $u$ to $v$ exactly when $vu^{-1}\in C_q$. Its complex adjacency matrix $A_q$ has entry $1$ at $(u,v)$ when there is an arc from $u$ to $v$, and entry $0$ otherwise.
    
    For every odd prime power $q\equiv 3\pmod{4}$, the matrix $A_q$ is not diagonalizable over $\mathbb C$. Equivalently, there do not exist an invertible complex matrix $P$ and a diagonal complex matrix $D$, both indexed by $G_q\times G_q$, with $A_qP=PD$.

## Source or original work

    Andriaherimanana Sarobidy Razafimahatratra. An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs. Section Four, Conjecture Four point One.

## Definitions and assumptions

    The parameter $q=p^n$ ranges over powers of odd primes $p$ with integer exponent $n\ge 1$ and $q\equiv 3\pmod{4}$. In particular, the range includes $q=3$.
