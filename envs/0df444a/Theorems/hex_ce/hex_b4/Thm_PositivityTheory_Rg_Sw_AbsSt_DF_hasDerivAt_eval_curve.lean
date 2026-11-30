-- Prove2me | Theorems.hex_ce.hex_b4.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_hasDerivAt_eval_curve
-- name    : PositivityTheory.Rg.Sw.AbsSt.DF.hasDerivAt_eval_curve
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:30:06.033334+00:00
-- url     : https://prove2.me/theorems/ceb4b3bf-61a3-52cb-af02-0a8531344c81
-- title:
--   DF: has Deriv At eval curve
-- statement:
--   The DF construction uses the has Deriv At eval curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtEvalCurve.lean#L26-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtEvalCurve.lean#L26-L49

import Mathlib
import Definitions.hex_49.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousEvX
import Definitions.hex_45.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtEvalCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.DF.hasDerivAt_eval_curve {σ : Type*} [Fintype σ] [DecidableEq σ] (Q : MvPolynomial σ ℂ) (w : ℝ → σ → ℂ)
    (w' : σ → ℂ) (h : ℝ) (hw : ∀ k, HasDerivAt (fun s => w s k) (w' k) h) :
    HasDerivAt (fun s => eval (w s) Q) (∑ k, eval (w h) (pderiv k Q) * w' k) h := by sorry
