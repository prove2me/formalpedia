-- Prove2me | Theorems.hex_7f.hex_5b.Thm_UpperTheory_ringHom_apply_smoothedEisensteinCoeff
-- name    : UpperTheory.ringHom_apply_smoothedEisensteinCoeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T17:31:19.274898+00:00
-- url     : https://prove2.me/theorems/7f5ba3ff-5dee-51ff-8a88-028f407bb488
-- title:
--   Upper Theory: ring Hom apply smoothed Eisenstein Coeff
-- statement:
--   The Upper Theory construction uses the ring Hom apply smoothed Eisenstein Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/RingHomApplySmoothedEisensteinCoeff.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/RingHomApplySmoothedEisensteinCoeff.lean#L30-L38

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_22.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_RingHomApplySmoothedEisensteinCoeff
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L

theorem UpperTheory.ringHom_apply_smoothedEisensteinCoeff :
    ∀ {K : Type} [Field K] [CharZero K] (s : K →+* K) (c : ℤ) (j M : ℕ) (ζ : K) (a₁ a₂ b₂ : ℤ), ζ ≠ 0 → s (ζ ^ a₂) = ζ ^ b₂ → ∀ n : ℕ, s (smF c j M ζ a₁ a₂ n) = smF c j M ζ a₁ b₂ n := by sorry
