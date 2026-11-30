-- Prove2me | Theorems.hex_b1.hex_bb.Thm_FourBlockIP_FPT_lemma_3_two_heavy
-- name    : FourBlockIP.FPT.lemma_3_two_heavy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:40:13.186109+00:00
-- url     : https://prove2.me/theorems/b1bb85a7-e2d2-5c61-8fcf-34207ac7d8e7
-- title:
--   Lemma 3 of KLL: two heavy multipliers give a symmetric integer step $p=v_{i_1}-v_{i_2}$
-- statement:
--   Let $v_i\in\mathbb R^n$ ($i\in I$, $I$ finite) and let $x=\sum_i\lambda_iv_i$ with $\lambda_i\ge0$. Suppose two distinct indices $i_1\neq i_2$ satisfy $\lambda_{i_1}\ge1$ and $\lambda_{i_2}\ge1$, and put $p=v_{i_1}-v_{i_2}$. Then $x-p$ and $x+p$ are again nonnegative combinations of the $v_i$ with the same total weight:
--
--   $$x-p=\sum_i\mu_iv_i,\qquad x+p=\sum_i\nu_iv_i,\qquad\mu,\nu\ge0,\qquad\sum_i\mu_i=\sum_i\nu_i=\sum_i\lambda_i .$$
--
--   Explicitly, $\mu=\lambda-e_{i_1}+e_{i_2}$ and $\nu=\lambda+e_{i_1}-e_{i_2}$. In Lemma 3 of Koutecký–Lassota–Ligthart, $v_i$ are vertices of an integral polytope $P$ and $\sum_i\lambda_i=k$, so this shows $x\pm p\in kP$ with $p\in\mathbb Z^n$. This is the first case of the argument that a non-vertex lattice point of $kP$ admits a symmetric integer step.
--
--   **Formalization Note** The vertices are indexed by an arbitrary finite type; membership in $kP$ is expressed through the representing multipliers.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 5, proof of Lemma 3 (variant of [PR21, Thm 3.1]): 'Caratheodory's theorem shows that x can be written as x = Σ_{i∈[ℓ]} λ_i v_i for ℓ ≤ d+1 vertices v_i of P with multipliers λ_i ≥ 0 satisfying Σ λ_i = k. If there exist two distinct indices i_1, i_2 so that λ_{i_1}, λ_{i_2} ≥ 1. Then p = v_{i_1} − v_{i_2} ∈ Z^n guarantees that x − p = Σ_{i∈[ℓ]∖{i_1,i_2}} λ_i v_i + (λ_{i_1} − 1)v_{i_1} + (λ_{i_2} + 1)v_{i_2} ∈ kP since all multipliers are nonnegative. Similarly, it holds that x + p ∈ kP.'

import Mathlib

namespace FourBlockIP.FPT

theorem lemma_3_two_heavy {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (v : ι → Fin n → ℝ)
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (i1 i2 : ι) (hne : i1 ≠ i2)
    (h1 : 1 ≤ lam i1) (h2 : 1 ≤ lam i2) :
    ∃ μ ν : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 ≤ ν i) ∧
      ∑ i, μ i = ∑ i, lam i ∧ ∑ i, ν i = ∑ i, lam i ∧
      ∑ i, μ i • v i = ∑ i, lam i • v i - (v i1 - v i2) ∧
      ∑ i, ν i • v i = ∑ i, lam i • v i + (v i1 - v i2) := by sorry

end FourBlockIP.FPT
