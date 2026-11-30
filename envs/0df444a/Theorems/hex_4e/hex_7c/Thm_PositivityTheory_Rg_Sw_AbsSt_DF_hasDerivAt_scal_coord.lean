-- Prove2me | Theorems.hex_4e.hex_7c.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_hasDerivAt_scal_coord
-- name    : PositivityTheory.Rg.Sw.AbsSt.DF.hasDerivAt_scal_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:12:08.765489+00:00
-- url     : https://prove2.me/theorems/4e7cb87b-6cf3-5d2e-a1ce-24c197eeb94d
-- title:
--   DF: has Deriv At scal coord
-- statement:
--   The DF construction uses the has Deriv At scal coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtEvalCurve.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtEvalCurve.lean#L51-L58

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

theorem PositivityTheory.Rg.Sw.AbsSt.DF.hasDerivAt_scal_coord (X : Fin n → ℝ) (y : Fin m → Fin n → ℂ) (h : ℝ) (k : Fin m × Fin n × Bool) :
    HasDerivAt (fun s => ept (scal (aH X s) y) k) ((X k.2.1 : ℂ) * ept (scal (aH X h) y) k) h := by sorry
