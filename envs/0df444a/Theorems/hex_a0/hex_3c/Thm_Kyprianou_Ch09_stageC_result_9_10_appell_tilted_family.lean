-- Prove2me | Theorems.hex_a0.hex_3c.Thm_Kyprianou_Ch09_stageC_result_9_10_appell_tilted_family
-- name    : Kyprianou.Ch09.stageC_result_9_10_appell_tilted_family
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:38.397153+00:00
-- url     : https://prove2.me/theorems/a03c7e7b-8d4a-560a-93c3-211b355fd46c
-- title:
--   Result 9.10, Tier-1 build L3: the Esscher-tilted Appell family, constructively
-- statement:
--   Node L3 of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9. For every tilt $\theta > 0$ the Esscher-tilted law $\mu_\theta \propto e^{-\theta Y}\,\mu$ has an Appell family of every order, constructed explicitly: the constants $\beta^{(\theta)}$ are defined by the tilted centring recursion $\sum_i \binom{k}{i} \beta^{(\theta)}_{k-i} \tilde v_i(\theta) = 0$ in the tilted moments $\tilde v_i(\theta) = \mathbb{E}[Y^i e^{-\theta Y}]/\mathbb{E}[e^{-\theta Y}]$ (finite of every order by exponential damping), and $Q^{(\theta)}_k(x) = \sum_i \binom{k}{i} \beta^{(\theta)}_{k-i} x^i$, which satisfies the ladder by the binomial identity and the centring by construction. This bypasses the corpus's Open existence node `AppellExistenceUniqueness`, which is not cited.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_appell_tilted_family :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hYsm : AEStronglyMeasurable Y μ)
    (n : ℕ),
    ∃ (β : ℝ → ℕ → ℝ) (Q : ℝ → ℕ → Polynomial ℝ),
      (∀ θ : ℝ, 0 < θ → β θ 0 = 1) ∧
      (∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 1 ≤ k →
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * β θ (k - i) *
          (if i = 0 then 1 else
            (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) /
              (∫ ω, Real.exp (-θ * Y ω) ∂μ))) = 0) ∧
      (∀ θ : ℝ, 0 < θ → ∀ k : ℕ,
        Q θ k = ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k i : ℝ) * β θ (k - i)) * Polynomial.X ^ i) ∧
      (∀ θ : ℝ, 0 < θ →
        B1.AppellPolynomialFamily
          ((ENNReal.ofReal (∫ ω, Real.exp (-θ * Y ω) ∂μ))⁻¹ •
            μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-θ * Y ω))))
          Y n (Q θ)) := by
  sorry

end Kyprianou.Ch09
