-- Prove2me | Theorems.hex_c6.hex_c7.Thm_ModelDimension_ChowFactor_eval_single_linForm
-- name    : ModelDimension.ChowFactor.eval_single_linForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:12:54.619084+00:00
-- url     : https://prove2.me/theorems/c6c7923d-a746-538f-8d17-522cce345d1d
-- title:
--   Chow Factor: eval single lin Form
-- statement:
--   The Chow Factor construction uses the eval single lin Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L21-L24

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

theorem ModelDimension.ChowFactor.eval_single_linForm (x : Fin n → ℂ) (j : Fin n) :
    eval (Pi.single j 1) (linForm x) = x j := by sorry
