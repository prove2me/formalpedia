-- Prove2me | Theorems.hex_7f.hex_68.Thm_GlobalTheory_KZ_CoefVal_norm_one_sub_pow_le
-- name    : GlobalTheory.KZ.CoefVal.norm_one_sub_pow_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:02:58.735053+00:00
-- url     : https://prove2.me/theorems/7f6831e9-6f9d-5643-ae33-2f544ca9fccc
-- title:
--   Coef Val: norm one sub pow le
-- statement:
--   The Coef Val construction uses the norm one sub pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefficientCongruenceOfTwistedValues.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefficientCongruenceOfTwistedValues.lean#L76-L82

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralBis
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.CoefVal
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KZ.CoefVal.norm_one_sub_pow_le {z : PadicAlgCl l} (hz : ‖z‖ = 1) (b : ℕ) : ‖1 - z ^ b‖ ≤ ‖1 - z‖ := by sorry
