-- Prove2me | Theorems.hex_c6.hex_11.Thm_Erdos274_erdos_274_variants_solvable
-- name    : Erdos274.erdos_274.variants.solvable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:45.172802+00:00
-- url     : https://prove2.me/theorems/c61183ca-eca3-4d60-952f-990fe7f384bd
-- title:
--   variants: solvable
-- statement:
--   **The Herzog–Schönheim conjecture for solvable groups**, cardinality form
--   (the right-hand side of upstream `erdos_274`, for solvable `G`).  `G` may be
--   infinite.  `hG` is kept, unused, to match upstream.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable.lean#L82-L87
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable.lean#L82-L87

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

theorem Erdos274.erdos_274.variants.solvable {G : Type*} [Group G]
    [Group.IsSolvable G] (hG : 1 < ENat.card G) {ι : Type*} [Fintype ι]
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by sorry
