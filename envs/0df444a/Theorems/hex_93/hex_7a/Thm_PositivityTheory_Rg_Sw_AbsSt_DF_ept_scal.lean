-- Prove2me | Theorems.hex_93.hex_7a.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_ept_scal
-- name    : PositivityTheory.Rg.Sw.AbsSt.DF.ept_scal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:13:47.789211+00:00
-- url     : https://prove2.me/theorems/937a87b4-4a18-5b4c-8701-51c2d94d3a94
-- title:
--   DF: ept scal
-- statement:
--   The DF construction uses the ept scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtEvalCurve.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtEvalCurve.lean#L18-L24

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

theorem PositivityTheory.Rg.Sw.AbsSt.DF.ept_scal (α : Fin n → ℝ) (x : Fin m → Fin n → ℂ) :
    ept (scal α x) = fun k => (α k.2.1 : ℂ) * ept x k := by sorry
