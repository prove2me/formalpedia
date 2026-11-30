-- Prove2me | Theorems.hex_78.hex_18.Thm_PriceCapacities_UpperBound_Support_lemma_6_6_gen
-- name    : PriceCapacities.UpperBound.Support.lemma_6_6_gen
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:19:31.048099+00:00
-- url     : https://prove2.me/theorems/7818cd31-e288-5364-82d5-1835b55842d8
-- title:
--   Lemma 6.6 — single-center distance covers in a finite-dimensional normed space
-- statement:
--   Let $S$ be a finite subset of a real normed space of finite dimension $d$. For $0<\rho<1/2$ there is a finite family $\mathcal B$ of nonnegative functions such that $$\log|\mathcal B|\leq5\bigl(\log(|S|+1)+(d+1)\log(2/\rho)\bigr).$$ For every center $c$ there are $b\in\mathcal B$ and a threshold $u\geq0$ such that $\operatorname{dist}(x,c)\leq\max(u,b(x))\leq(1+\rho)\operatorname{dist}(x,c)$ for every $x\in S$. This is the single-center geometric estimate used to cover normalized Euclidean sampling errors.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Nets.lean#L489

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
open CapCoreset

namespace PriceCapacities.UpperBound.Support

theorem lemma_6_6_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset E) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    ∃ 𝓑 : Finset (E → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤
        5 * (Real.log (S.card + 1) + (Module.finrank ℝ E + 1) * Real.log (2 / ρ)) ∧
      ∀ c : E, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by sorry

end PriceCapacities.UpperBound.Support
