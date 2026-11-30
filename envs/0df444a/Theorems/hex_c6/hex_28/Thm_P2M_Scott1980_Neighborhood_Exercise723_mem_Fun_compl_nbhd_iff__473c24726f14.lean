-- Prove2me | Theorems.hex_c6.hex_28.Thm_P2M_Scott1980_Neighborhood_Exercise723_mem_Fun_compl_nbhd_iff__473c24726f14
-- name    : P2M_Scott1980_Neighborhood_Exercise723_mem_Fun_compl_nbhd_iff__473c24726f14
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:06.179525+00:00
-- url     : https://prove2.me/theorems/c6288f09-f530-531b-996f-5fd6b9691581
-- title:
--   P2 M Scott1980 Neighborhood Exercise723 mem Fun compl nbhd iff  473c24726f14: P2 M Scott1980 Neighborhood Exercise723 mem Fun compl nbhd iff  473c24726f14
-- statement:
--   **Bounded-quantifier reformulation** of `mem_Fun_compl_nbhd_iff`, avoiding `decodeList`/
--   `bitsCode` for the outer existential (feeding directly into `RecDecidable.bExists`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1127-L1137
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1127-L1137

import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
import Definitions.hex_a0.hex_50.Def_Scott1980_Neighborhood_Exercise723
import Theorems.hex_b8.hex_d3.Thm_Scott1980_Neighborhood_Exercise514_Fun_mono
import Theorems.hex_80.hex_e1.Thm_Scott1980_Neighborhood_Exercise514_num_succ_left_gt
import Theorems.hex_ae.hex_e2.Thm_Scott1980_Neighborhood_Exercise514_tag_cons
import Theorems.hex_ad.hex_9d.Thm_Scott1980_Neighborhood_Exercise514_tag_injective
import Theorems.hex_21.hex_e7.Thm_Scott1980_Neighborhood_Exercise514_tag_nil
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_cons
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_nil


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise723
open Scott1980.Neighborhood Example78 NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise513 (tri num numP unnum nextCell numP_unnum)
open Scott1980.Neighborhood.Exercise514 (tag tag_nil tag_cons Fun Fun_mono entries
  num_succ_left_gt tag_injective)

theorem P2M_Scott1980_Neighborhood_Exercise723_mem_Fun_compl_nbhd_iff__473c24726f14 (n m j : ℕ) :
    j ∈ Fun (nbhd n)ᶜ (nbhd m)ᶜ ↔
      ∃ c, c < n ∧ n.testBit c = true ∧ untagVal c = j ∧
        ∀ i ∈ decodeList (untagList c), bitAt m i = 1 := by sorry

alias «Scott1980».«Neighborhood».«Exercise723».«mem_Fun_compl_nbhd_iff'» := P2M_Scott1980_Neighborhood_Exercise723_mem_Fun_compl_nbhd_iff__473c24726f14
