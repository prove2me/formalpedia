-- Prove2me | Theorems.hex_a1.hex_be.Thm_GlobalTheory_JSW_Cut_cell_eq_of_mem
-- name    : GlobalTheory.JSW.Cut.cell_eq_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:34:59.350778+00:00
-- url     : https://prove2.me/theorems/a1beadaf-97d6-54dd-8975-7003e7dd6291
-- title:
--   Cut: cell eq of mem
-- statement:
--   The Cut construction uses the cell eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDoubleCosetCellFiniteDisjointIUnion.lean#L11-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDoubleCosetCellFiniteDisjointIUnion.lean#L11-L31

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_34.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDoubleCosetCellFiniteDisjointIUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open Pointwise
variable {F : Type} [NormedField F] {n : ℕ}

theorem GlobalTheory.JSW.Cut.cell_eq_of_mem (B' : Subgroup (GL (Fin n) F)) {x y g : GL (Fin n) F}
    (hx : g ∈ cell x (B' : Set (GL (Fin n) F))) (hy : g ∈ cell y (B' : Set (GL (Fin n) F))) :
    cell x (B' : Set (GL (Fin n) F)) = cell y (B' : Set (GL (Fin n) F)) := by sorry
