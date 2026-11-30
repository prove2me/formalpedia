-- Prove2me | Theorems.hex_9d.hex_21.Thm_MacMahon_partition_sum_relabel
-- name    : MacMahon.partition_sum_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:45:41.717135+00:00
-- url     : https://prove2.me/theorems/9d212165-0fdc-5b7a-bdff-be8711f48d3b
-- title:
--   Mac Mahon: partition sum relabel
-- statement:
--   The Mac Mahon construction uses the partition sum relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean#L25-L31
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Classification.lean#L25-L31

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators

theorem MacMahon.partition_sum_relabel (e : Equiv.Perm Label) (a : Inventory) (s : Finset Label) :
    (∑ p, twoTriangles s p * relabel e a p) =
      ∑ p, twoTriangles (s.map e.toEmbedding) p * a p := by sorry
