-- Prove2me | Theorems.hex_ca.hex_45.Thm_FourBlockIP_Prop9_feasible_iff_uniform_aggregated
-- name    : FourBlockIP.Prop9.feasible_iff_uniform_aggregated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:04:30.46831+00:00
-- url     : https://prove2.me/theorems/ca45436a-b001-50c9-b1ed-31172edc39dd
-- title:
--   Uniform linking blocks: aggregating the local variables into $z=\sum_i x_i$ (Koutecký–Lassota–Ligthart, proof of Proposition 9)
-- statement:
--   Consider a 4-block integer program with constraint matrix
--
--   $$\begin{pmatrix} A_0 & B_1 & B_2 & \cdots & B_n\\ C_1 & D_1 & & & \\ \vdots & & \ddots & & \\ C_n & & & & D_n\end{pmatrix},$$
--
--   right-hand side $(b_0,b_1,\dots,b_n)$ and variable bounds $l\le x\le u$, where $x=(x_0,x_1,\dots,x_n)$ with global part $x_0\in\mathbb Z^p$ and local parts $x_i\in\mathbb Z^t$. Suppose the linking blocks are uniform: $B_1=\dots=B_n=B$ for a single matrix $B\in\mathbb Z^{r\times t}$.
--
--   Then $x$ is feasible, i.e.
--
--   $$A_0x_0+\sum_{i=1}^nB_ix_i=b_0,\qquad C_ix_0+D_ix_i=b_i\ (i\in[n]),\qquad l\le x\le u,$$
--
--   if and only if there is an aggregated vector $z\in\mathbb Z^t$ with
--
--   1. $z=\sum_{i=1}^n x_i$;
--   2. $A_0x_0+Bz=b_0$;
--   3. $\sum_{i=1}^n l_i\le z\le\sum_{i=1}^n u_i$ (componentwise, where $l_i,u_i$ are the bounds of the block $x_i$);
--   4. $C_ix_0+D_ix_i=b_i$ for every $i\in[n]$, and $l\le x\le u$.
--
--   This is the reformulation behind Proposition 9: with uniform linking blocks, the $r$ global equality constraints only depend on the $p+t$ variables $y=(x_0,z)$, so they can be moved into the side constraints $Vy\le w$ of the framework (Lemma 7), together with the admissible aggregated bounds on $z$, while the coupling $z=\sum_ix_i$ and the local constraints form an $n$-fold system.
--
--   **Formalization Note** The instance is the platform's `FourBlockIP.FPT.Instance`; uniformity is the hypothesis $B_i=B$ for all $i$. Condition 3 is implied by the others and is stated because the source adds it as an admissible bound.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 15, proof of Proposition 9: 'By writing y = (x_0, z) for z ∈ Z^t, it becomes clear that the top t rows encode z = Σ_{i∈[n]} x_i ... The uniformity of the global constraints allows us to encode A_0x_0 + Bx_1 + ··· + Bx_n = A_0x_0 + Bz = b_0 directly in Vy ≤ w. In addition ... we add the global variable bounds l_0 ≤ x_0 ≤ u_0 and admissible aggregated variable bounds Σ_{i∈[n]} l_i ≤ z ≤ Σ_{i∈[n]} u_i'.

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data

namespace FourBlockIP.Prop9

open FourBlockIP.FPT

theorem feasible_iff_uniform_aggregated (I : Instance) (B : Matrix (Fin I.r) (Fin I.t) ℤ)
    (hB : ∀ i, I.B i = B) (x : Var I → ℤ) :
    Feasible I x ↔
      ∃ z : Fin I.t → ℤ, (∀ j, z j = ∑ i, x (.inr (i, j))) ∧
        (∀ a, (∑ j, I.A0 a j * x (.inl j)) + (∑ j, B a j * z j) = I.b0 a) ∧
        (∀ j, (∑ i, I.l (.inr (i, j))) ≤ z j ∧ z j ≤ ∑ i, I.u (.inr (i, j))) ∧
        (∀ i a, (∑ j, I.C i a j * x (.inl j)) + (∑ j, I.D i a j * x (.inr (i, j))) = I.bi i a) ∧
        (∀ j, I.l j ≤ x j ∧ x j ≤ I.u j) := by sorry

end FourBlockIP.Prop9
