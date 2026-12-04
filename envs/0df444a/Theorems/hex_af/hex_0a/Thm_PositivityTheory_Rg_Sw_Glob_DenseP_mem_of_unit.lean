-- Prove2me | Theorems.hex_af.hex_0a.Thm_PositivityTheory_Rg_Sw_Glob_DenseP_mem_of_unit
-- name    : PositivityTheory.Rg.Sw.Glob.DenseP.mem_of_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:53:55.518355+00:00
-- url     : https://prove2.me/theorems/af0a5192-f1be-574d-bc69-5a1b75315dfb
-- title:
--   Dense P: mem of unit
-- statement:
--   The Dense P construction uses the mem of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseA.lean#L174-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseA.lean#L174-L252

import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD
import Definitions.hex_88.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseA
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DenseP.mem_of_unit (h : GR n) (hd : IsUnit (mR h).toBlocks₂₂.det) : h ∈ Subgroup.closure (genSet n) := by sorry
