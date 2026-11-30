-- Prove2me | Theorems.hex_9d.hex_81.Thm_Erdos274_Group_ExactCovering_quotient_mapped_leftCosets_pairwiseDisjoint_iff_part_eq_commonCore
-- name    : Erdos274.Group.ExactCovering.quotient_mapped_leftCosets_pairwiseDisjoint_iff_part_eq_commonCore
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:25.046855+00:00
-- url     : https://prove2.me/theorems/9d813cca-763c-4acf-8440-ba3641802697
-- title:
--   Exact Covering: quotient mapped left Cosets pairwise Disjoint iff part eq common Core
-- statement:
--   Equivalently, exactness of the selected-part quotient shadow occurs precisely when the selected
--   normal part is the cover's common normal core.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L156-L172
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean#L156-L172

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
variable (P : Group.ExactCovering G ι)

theorem Erdos274.Group.ExactCovering.quotient_mapped_leftCosets_pairwiseDisjoint_iff_part_eq_commonCore
    (i : ι) [(P.parts i).Normal] :
    (Set.univ : Set ι).PairwiseDisjoint (fun j ↦
      (QuotientGroup.mk' (P.parts i)) (P.reps j) •
        ((P.parts j).map (QuotientGroup.mk' (P.parts i)) :
          Set (G ⧸ P.parts i))) ↔
      P.parts i = P.commonCore := by sorry
