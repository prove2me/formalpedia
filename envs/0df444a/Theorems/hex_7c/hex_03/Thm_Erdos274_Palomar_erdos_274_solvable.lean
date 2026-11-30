-- Prove2me | Theorems.hex_7c.hex_03.Thm_Erdos274_Palomar_erdos_274_solvable
-- name    : Erdos274.Palomar.erdos_274_solvable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:49.017235+00:00
-- url     : https://prove2.me/theorems/7c036103-df7d-5122-831c-e1e02eef4fae
-- title:
--   Palomar: erdos 274 solvable
-- statement:
--   The Palomar construction uses the erdos 274 solvable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Solution.lean#L27-L31
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Solution.lean#L27-L31

module
public import Definitions.hex_0a.hex_32.Def_Erdos274_KnownCases_Solvable
public import Definitions.hex_dc.hex_93.Def_Erdos274_Solution
set_option autoImplicit true
@[expose] public section
public section
open scoped Pointwise Cardinal
open Erdos274 Erdos274.Palomar

theorem Erdos274.Palomar.erdos_274_solvable {G : Type*} [Group G]
    [Group.IsSolvable G] (hG : 1 < ENat.card G) {ι : Type*} [Fintype ι]
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by sorry
