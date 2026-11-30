-- Prove2me | Theorems.hex_77.hex_66.Thm_Erdos274_herzog_schonheim_variants_solvable
-- name    : Erdos274.herzog_schonheim.variants.solvable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:25.672504+00:00
-- url     : https://prove2.me/theorems/776667dd-c674-432a-bae5-5d538bcbd1e8
-- title:
--   variants: solvable
-- statement:
--   **The Herzog–Schönheim conjecture for solvable groups**, index form:
--   upstream `herzog_schonheim` with `[Group.IsSolvable G]` added.  `G` may be
--   infinite.  `hG` is kept, unused, to match upstream.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable.lean#L71-L77
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable.lean#L71-L77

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
set_option linter.unusedVariables false

theorem Erdos274.herzog_schonheim.variants.solvable {G : Type*} [Group G]
    [Group.IsSolvable G] (hG : 1 < ENat.card G) {ι : Type*} [Fintype ι]
    (hι : 1 < Fintype.card ι) (P : Group.ExactCovering G ι) :
    ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by sorry
