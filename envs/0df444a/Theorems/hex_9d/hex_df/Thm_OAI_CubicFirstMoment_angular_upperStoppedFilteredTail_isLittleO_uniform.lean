-- Prove2me | Theorems.hex_9d.hex_df.Thm_OAI_CubicFirstMoment_angular_upperStoppedFilteredTail_isLittleO_uniform
-- name    : OAI.CubicFirstMoment.angular_upperStoppedFilteredTail_isLittleO_uniform
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T04:22:43.849082+00:00
-- url     : https://prove2.me/theorems/9ddf5302-a0f8-4c76-8238-7686b41b2055
-- title:
--   OAI.CubicFirstMoment.angular_upperStoppedFilteredTail_isLittleO_uniform: intermediate lemma from OpenAI, An unconditional first moment for cubic Gauss sums (result family 023)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CubicFirstMoment.patterson_firstMoment`, `OAI.CubicFirstMoment.patterson_angularComparison` and `OAI.CubicFirstMoment.patterson_angularCancellation`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An unconditional first moment for cubic Gauss sums (result family 023)*, OpenAI Math Release, September 25, 2026, result family 23, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.CubicFirstMoment.angular_upperStoppedFilteredTail_isLittleO_uniform` of [lean/OAI/NumberTheory/CubicMoment/Angular/AngularUpperLowTailUniform.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/CubicMoment/Angular/AngularUpperLowTailUniform.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.CubicFirstMoment`, with `open Filter MeasureTheory`, `open scoped BigOperators`):
--
--   ```lean
--   theorem angular_upperStoppedFilteredTail_isLittleO_uniform (hpnt : PrimaryPrimePNT) {C : ℝ}
--       (hMV : MontgomeryVaughanBound C) (hC : 0 ≤ C)
--       (hHuxley : HuxleyAdditiveLargeSieve) :
--       ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1/12 ∧
--         ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ (ρ ξ ε : ℝ),
--         1 < ρ → ρ ≤ 2 → 0 ≤ ε → ρ ≤ (2:ℝ)^ε → ξ+ε < κ/2 →
--         ∀ (m : ℕ) (H T : ℝ → ℝ),
--           (∀ᶠ X : ℝ in atTop, Real.log X ≤ T X) →
--           (∀ᶠ X : ℝ in atTop, 1 ≤ H X) →
--           (∀ᶠ X : ℝ in atTop, H X ≤ X^(1/2:ℝ)) →
--           (fun X => ∑ i ∈ Finset.range m, angular_upperStoppedFilteredArity ℓ i κ ρ ξ (H X) (T X) X)
--             =o[atTop] firstMomentScale
--   ```
--
--   **Definitions.** The statement is written with `OAI.CubicFirstMoment.MontgomeryVaughanBound` (definitions bundle `OAIQ096A002` of this split); `OAI.CubicFirstMoment.HuxleyAdditiveLargeSieve` and `OAI.CubicFirstMoment.PrimaryPrimePNT` (definitions bundle `OAIQ096A007` of this split); `OAI.CubicFirstMoment.angular_upperStoppedFilteredArity` (definitions bundle `OAIQ096A011` of this split); `OAI.CubicFirstMoment.firstMomentScale` (the published bundle `Def_PattersonFirstMoment`).
--
--   **Used by.** The proof of `OAI.CubicFirstMoment.primeProductGaussTail_angular_isLittleO_proved` of this split imports it.
-- source:
--   OpenAI, An unconditional first moment for cubic Gauss sums (result family 023), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 23; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-unconditional-first-moment-for-cubic-Gauss-sums-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/CubicMoment/Angular/AngularUpperLowTailUniform.lean (declaration OAI.CubicFirstMoment.angular_upperStoppedFilteredTail_isLittleO_uniform)

import Mathlib
import Definitions.hex_a1.hex_1b.Def_PattersonFirstMoment
import Definitions.hex_cf.hex_6b.Def_OAIQ096A011

section

attribute [-instance] _root_.W21.instNorm _root_.instMeasurableSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace CubicFirstMoment
variable (ℓ : ℤ)

theorem angular_upperStoppedFilteredTail_isLittleO_uniform (hpnt : PrimaryPrimePNT) {C : ℝ}
    (hMV : MontgomeryVaughanBound C) (hC : 0 ≤ C)
    (hHuxley : HuxleyAdditiveLargeSieve) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1/12 ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ (ρ ξ ε : ℝ),
      1 < ρ → ρ ≤ 2 → 0 ≤ ε → ρ ≤ (2:ℝ)^ε → ξ+ε < κ/2 →
      ∀ (m : ℕ) (H T : ℝ → ℝ),
        (∀ᶠ X : ℝ in atTop, Real.log X ≤ T X) →
        (∀ᶠ X : ℝ in atTop, 1 ≤ H X) →
        (∀ᶠ X : ℝ in atTop, H X ≤ X^(1/2:ℝ)) →
        (fun X => ∑ i ∈ Finset.range m, angular_upperStoppedFilteredArity ℓ i κ ρ ξ (H X) (T X) X)
          =o[atTop] firstMomentScale := by
  sorry

end CubicFirstMoment

end

end OAI
end
