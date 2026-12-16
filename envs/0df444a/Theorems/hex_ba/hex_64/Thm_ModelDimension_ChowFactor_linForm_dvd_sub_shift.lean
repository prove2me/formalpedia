-- Prove2me | Theorems.hex_ba.hex_64.Thm_ModelDimension_ChowFactor_linForm_dvd_sub_shift
-- name    : ModelDimension.ChowFactor.linForm_dvd_sub_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:30.004478+00:00
-- url     : https://prove2.me/theorems/ba64cd20-4795-5ef9-bc1c-cbdcc0e0a1c4
-- title:
--   Chow Factor: lin Form dvd sub shift
-- statement:
--   The Chow Factor construction uses the lin Form dvd sub shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L36-L48

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_b2.hex_96.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EvalEqZeroOfCommonZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.ChowFactor
noncomputable section
variable {n : ℕ}

theorem ModelDimension.ChowFactor.linForm_dvd_sub_shift (x c : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    linForm x ∣ p - shiftHom x c p := by sorry
