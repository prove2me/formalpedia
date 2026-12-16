-- Prove2me | Theorems.hex_66.hex_5b.Thm_ModelDimension_ChowFactor_eval_linForm
-- name    : ModelDimension.ChowFactor.eval_linForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:13:27.77178+00:00
-- url     : https://prove2.me/theorems/665b062d-75ac-569c-90c7-ff9e6cd08677
-- title:
--   Chow Factor: eval lin Form
-- statement:
--   The Chow Factor construction uses the eval lin Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L12-L13

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_b2.hex_96.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EvalEqZeroOfCommonZero
import Theorems.hex_c6.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_eval_linForm_ac5ee2b833c2
import Theorems.hex_6c.hex_07.Thm_P2M_GroundTheory_Heights__Heights_GoodChartZeroSet_eval_linForm_717c7b580fff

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

theorem ModelDimension.ChowFactor.eval_linForm (x u : Fin n → ℂ) : eval u (linForm x) = ∑ j, u j * x j := by sorry
