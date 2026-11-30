-- Prove2me | Theorems.hex_95.hex_d7.Thm_PositivityTheory_Rg_Sw_WR_B_dirC_Am_entry
-- name    : PositivityTheory.Rg.Sw.WR.B.dirC_Am_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T09:00:21.92201+00:00
-- url     : https://prove2.me/theorems/95d7f1cc-8e92-40e7-a7f4-581a2d679cba
-- title:
--   B: dir C Am entry
-- statement:
--   The B construction uses the dir C Am entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MollifiedIntegrability/ClsBoundB.lean#L214-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MollifiedIntegrability/ClsBoundB.lean#L214-L224

import Definitions.hex_44.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundA
import Definitions.hex_9a.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ClsBoundB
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.B
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.WR.B.dirC_Am_entry (s : ℂ) (y : E n) (a b k l : Fin n) :
    dirC (fun y => Am s y a b) (vkl k l) y = -(Complex.I * s * Matrix.single l k (1 : ℂ) a b) := by sorry
