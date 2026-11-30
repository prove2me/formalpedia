-- Prove2me | Theorems.hex_b7.hex_19.Thm_PositivityTheory_Xgp_gram_grad_line_deriv
-- name    : PositivityTheory.Xgp.gram_grad.line_deriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:07:21.816722+00:00
-- url     : https://prove2.me/theorems/b7195d75-c88e-5704-9ed4-f6984d71fe97
-- title:
--   gram grad: line deriv
-- statement:
--   The gram grad construction uses the line deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/TripleDeriv.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/TripleDeriv.lean#L24-L27

import Mathlib
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.gram_grad

theorem PositivityTheory.Xgp.gram_grad.line_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (x : E) (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 := by sorry
