-- Prove2me | Theorems.hex_d9.hex_07.Thm_PositivityTheory_Rg_Sw_AbsSt_locOp
-- name    : PositivityTheory.Rg.Sw.AbsSt.locOp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:17:06.523296+00:00
-- url     : https://prove2.me/theorems/d9070996-4bf8-5905-aa3e-29c01227ffb8
-- title:
--   Abs St: loc Op
-- statement:
--   The Abs St construction uses the loc Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpC.lean#L95-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpC.lean#L95-L111

import Mathlib
import Definitions.hex_9a.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SphericalCharacterInvCompact
import Definitions.hex_63.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw LocOpA
variable {n : ℕ}
set_option maxHeartbeats 800000

theorem PositivityTheory.Rg.Sw.AbsSt.locOp : LV → Iwa → Mult → HolParam → LocOp := by sorry
