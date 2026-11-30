-- Prove2me | Theorems.hex_4c.hex_85.Thm_PositivityTheory_RgUd_CellA_wOpen_two
-- name    : PositivityTheory.RgUd.CellA.wOpen_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:51.774142+00:00
-- url     : https://prove2.me/theorems/4c85397e-4889-521f-94ee-7b2d37e6dfdf
-- title:
--   Cell A: w Open two
-- statement:
--   The Cell A construction uses the w Open two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/BlockIndexOfWeylShuffle.lean#L43-L59

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RgUd_CellA_hdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {r m : ℕ}

theorem PositivityTheory.RgUd.CellA.wOpen_two : wOpen (dd r m) (hdd r m) = w2 r m := by sorry
