-- Prove2me | Theorems.hex_7d.hex_a6.Thm_PositivityTheory_Rg_Sw_AbsSt_first_cayley_block_eq
-- name    : PositivityTheory.Rg.Sw.AbsSt.first_cayley_block_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:15:47.766723+00:00
-- url     : https://prove2.me/theorems/7da6ecac-7d05-5f1f-bd76-2b19935822e7
-- title:
--   Abs St: first cayley block eq
-- statement:
--   The Abs St construction uses the first cayley block eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolomorphicSectionExtensionExists.lean#L73-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HolomorphicSectionExtensionExists.lean#L73-L73

import Mathlib
import Definitions.hex_5c.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SphericalSectionContinuousNeZero
import Definitions.hex_55.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolomorphicSectionExtensionExists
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
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.first_cayley_block_eq (M : M2 n) : u1 M = Complex.I • M.toBlocks₂₁ + M.toBlocks₂₂ := by sorry
