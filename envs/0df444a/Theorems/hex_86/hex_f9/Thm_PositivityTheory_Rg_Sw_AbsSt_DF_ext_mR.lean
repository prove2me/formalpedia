-- Prove2me | Theorems.hex_86.hex_f9.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_ext_mR
-- name    : PositivityTheory.Rg.Sw.AbsSt.DF.ext_mR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:15:07.653669+00:00
-- url     : https://prove2.me/theorems/86f92548-8cd7-5bcb-8197-5f80ab588ab3
-- title:
--   DF: ext m R
-- statement:
--   The DF construction uses the ext m R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/BlocksRel.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/BlocksRel.lean#L18-L18

import Mathlib
import Definitions.hex_86.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GaussPart
import Definitions.hex_7c.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BlocksRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.DF.ext_mR {g h : GR n} (e : mR g = mR h) : g = h := by sorry
