-- Prove2me | Theorems.hex_8f.hex_e6.Thm_UpperTheory_Reformulated_B_CoefficientsOfField_coef_of_field
-- name    : UpperTheory.Reformulated.B.CoefficientsOfField.coef_of_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:07.015081+00:00
-- url     : https://prove2.me/theorems/8fe6a5c8-b792-59d5-a2d9-6313b07c6cac
-- title:
--   Coefficients Of Field: coef of field
-- statement:
--   The Coefficients Of Field construction uses the coef of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoefficientsOfField.lean#L6-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoefficientsOfField.lean#L6-L22

import Mathlib
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_3a.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralIffNormLeOne
import Definitions.hex_26.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_dd.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoefficientsOfField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CoefficientsOfField.coef_of_field :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)]
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] ↥K],
    ∃ (c : UpperTheory.V.HV.Coef l),
      ∀ x ∈ K,
        ‖x‖ ≤ (1 : ℝ) → x ∈ c.O := by sorry
