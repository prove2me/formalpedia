-- Prove2me | Theorems.hex_ad.hex_8c.Thm_GlobalTheory_DSUFromSU_weylDenom_sub_const
-- name    : GlobalTheory.DSUFromSU.weylDenom_sub_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:20:17.645984+00:00
-- url     : https://prove2.me/theorems/ad8c9953-265a-5241-b87c-99fca7a9186e
-- title:
--   DSUFrom SU: weyl Denom sub const
-- statement:
--   The DSUFrom SU construction uses the weyl Denom sub const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesCharacterOfParameter.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesCharacterOfParameter.lean#L120-L121

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
import Definitions.hex_e9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescent
import Definitions.hex_16.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCharFnExt
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesCharacterOfParameter
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_DSSU_exists_isHaarMeasure_SUJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.HCChar GlobalTheory.SUChar GlobalTheory.Published
open GlobalTheory.Orb (ujMat ujRep IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset IsParS IsParU IsHCS IsHCU Ext exists_isHaarMeasure_SUJ)
open GlobalTheory.DSId (IsHCDS)
open GlobalTheory.SqIntSU (scalarMul unitScalar)
open GlobalTheory GlobalTheory.DSUFromSU
variable {n : ℕ}

theorem GlobalTheory.DSUFromSU.weylDenom_sub_const (θ : Fin n → ℝ) (φ : ℝ) : weylDenom (fun a => θ a - φ) = weylDenom θ := by sorry
