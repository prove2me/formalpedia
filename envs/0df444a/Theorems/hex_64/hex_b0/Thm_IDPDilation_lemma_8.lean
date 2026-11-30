-- Prove2me | Theorems.hex_64.hex_b0.Thm_IDPDilation_lemma_8
-- name    : IDPDilation.lemma_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:47:03.729368+00:00
-- url     : https://prove2.me/theorems/64b0edaa-551a-4a5e-b883-8a4670720790
-- title:
--   Bounded-coefficient matrices have the IDP after an explicit dilation (Ligthart, Lemma 8)
-- statement:
--   Let $m,\Delta\in\mathbb Z_{\ge0}$. Put
--
--   $$K=\bigl(2(4m+1)\max(\Delta,1)+1\bigr)^m,\qquad M=K\cdot\operatorname{lcm}(1,2,\dots,K).$$
--
--   Then $M$ is a positive integer with $M\le 2^{5K}$, and the class of matrices $A\in\{-\Delta,\dots,\Delta\}^{m\times n}$ (with $m$ rows, entries bounded by $\Delta$ in absolute value, and any number $n$ of columns) has the integer decomposition property after an $M$-dilation.
--
--   That is, for every such $A$ and every $b\in\mathbb Z^m$, the polyhedron
--
--   $$M\cdot\{x\in\mathbb R^n_{\ge0}: Ax=b\}=\{x\in\mathbb R^n_{\ge0}:Ax=Mb\}$$
--
--   has the IDP. For every $k\in\mathbb Z_{\ge0}$, each integral point of its $k$-dilation is a sum of $k$ integral points of the polyhedron itself.
--
--   This is the base case of Ligthart's dilation bounds: with Lemma 17 it gives the periodic convexity of value functions of integer programs with $m$ rows and coefficients bounded by $\Delta$ (Theorem 1), with a period independent of the number of variables $n$.
--
--   **Formalization Note** The source states the existence of $M=2^{O((\sqrt m\Delta)^m)}$. Here an explicit, larger value $M=K\,\operatorname{lcm}(1..K)\le 2^{5K}$ with $K=(2(4m+1)\max(\Delta,1)+1)^m$ is given. The class is $\{S : S.1=m \wedge \forall i\,j,\ |S.A_{ij}|\le\Delta\}$ and the IDP is the platform's `IDPAfterDilation`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, pp. 8-9, Lemma 8 (with Definition 4, p. 6). The source proves M = 2^{O((√m Δ)^m)} via Cramer's rule and Bruns-Gubeladze Thm 2.2.12; this formalization gives the explicit value M = K·lcm(1,...,K) ≤ 2^{5K}, K = (2(4m+1)max(Δ,1)+1)^m, obtained by the n-fold argument of Lemma 9 / Corollary 12 with single-column blocks.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem lemma_8 (m Δ : ℕ) :
    0 < (2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id ∧
    (2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id ≤
      2 ^ (5 * (2 * (4 * m + 1) * max Δ 1 + 1) ^ m) ∧
    IDPAfterDilation {S : SizedMatrix | S.1 = m ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)}
      ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id) := by sorry

end IDPDilation
