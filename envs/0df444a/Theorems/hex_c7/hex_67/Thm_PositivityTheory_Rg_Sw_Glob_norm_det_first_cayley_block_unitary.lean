-- Prove2me | Theorems.hex_c7.hex_67.Thm_PositivityTheory_Rg_Sw_Glob_norm_det_first_cayley_block_unitary
-- name    : PositivityTheory.Rg.Sw.Glob.norm_det_first_cayley_block_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:17:42.16874+00:00
-- url     : https://prove2.me/theorems/c767d77d-edad-5363-94c8-6b5202fd02d5
-- title:
--   Glob: norm det first cayley block unitary
-- statement:
--   The Glob construction uses the norm det first cayley block unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SplitB.lean#L70-L73

import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_c8.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SplitB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.norm_det_first_cayley_block_unitary {g : M2 n} (h1 : g * gᴴ = 1) (h2 : g * JJ n * gᴴ = JJ n) : ‖(u1 g).det‖ = 1 := by sorry
