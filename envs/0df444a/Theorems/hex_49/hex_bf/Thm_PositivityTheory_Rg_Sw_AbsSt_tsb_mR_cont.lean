-- Prove2me | Theorems.hex_49.hex_bf.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_mR_cont
-- name    : PositivityTheory.Rg.Sw.AbsSt.tsb_mR_cont
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:56.575246+00:00
-- url     : https://prove2.me/theorems/49bfb2a8-8303-42a7-8c8c-2573a6d83373
-- title:
--   Abs St: tsb m R cont
-- statement:
--   The Abs St construction uses the tsb m R cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/DifferentiableSecondCayleyBlockDilation.lean#L12-L13

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw

theorem PositivityTheory.Rg.Sw.AbsSt.tsb_mR_cont (n : ℕ) : Continuous (mR : GR n → M2 n) := by sorry
