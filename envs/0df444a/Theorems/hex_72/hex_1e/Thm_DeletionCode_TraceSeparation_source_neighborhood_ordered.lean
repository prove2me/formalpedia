-- Prove2me | Theorems.hex_72.hex_1e.Thm_DeletionCode_TraceSeparation_source_neighborhood_ordered
-- name    : DeletionCode.TraceSeparation.source_neighborhood_ordered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T06:37:26.940596+00:00
-- url     : https://prove2.me/theorems/721e5d18-6524-4e9a-bd93-7eb19d368cee
-- title:
--   Trace Separation: source neighborhood ordered
-- statement:
--   The Trace Separation construction uses the source neighborhood ordered property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/TraceSeparation.lean#L170-L175
-- source:
--   https://github.com/eengad/deletion-codes-lean/blob/24d093a4db95895a7206d8a23dbe2d7922258701/DeletionCode/TraceSeparation.lean#L170-L175

import Definitions.hex_99.hex_14.Def_DeletionCode_FiniteConflictGraph
import Definitions.hex_d0.hex_79.Def_DeletionCode_TraceSeparation
set_option autoImplicit true
open DeletionCode DeletionCode.TraceSeparation
open AlignmentTrace FiniteConflictGraph

theorem DeletionCode.TraceSeparation.source_neighborhood_ordered {trace : Trace} {L : ℕ} (hL : 1 ≤ L)
    (hsep : Separated (4 * L) trace) (i j : Fin trace.length)
    (hi : EditIndex trace i) (hj : EditIndex trace j) (hij : i.val < j.val) :
    neighborhoodRight L (trace.sourcePosition i.val) ≤
      neighborhoodLeft L (trace.sourcePosition j.val) := by sorry
