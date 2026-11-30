-- Prove2me | Theorems.hex_ba.hex_9a.Thm_Erdos274_erdos_274_variants_solvable_fintype
-- name    : Erdos274.erdos_274.variants.solvable_fintype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:14.181298+00:00
-- url     : https://prove2.me/theorems/ba9a48d8-5937-4e44-9e7d-b0a1d8f71f3b
-- title:
--   variants: solvable fintype
-- statement:
--   The cardinality form in the shape of upstream `erdos_274.variants.abelian`,
--   with `[CommGroup G]` replaced by `[Group G] [Group.IsSolvable G]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable.lean#L91-L96
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable.lean#L91-L96

module
public import Definitions.hex_ab.hex_73.Def_Erdos274_KnownCases_Solvable_Step4
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_0a.hex_32.Def_Erdos274_KnownCases_Solvable
set_option autoImplicit true
@[expose] public section
public section
open scoped Pointwise Cardinal
open Erdos274

theorem Erdos274.erdos_274.variants.solvable_fintype {G : Type*} [Fintype G] [Group G]
    [Group.IsSolvable G] (hG : 1 < Fintype.card G) {ι : Type*} [Fintype ι]
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by sorry
