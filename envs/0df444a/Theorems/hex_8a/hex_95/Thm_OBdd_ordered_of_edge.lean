-- Prove2me | Theorems.hex_8a.hex_95.Thm_OBdd_ordered_of_edge
-- name    : OBdd.ordered_of_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T07:00:05.394+00:00
-- url     : https://prove2.me/theorems/8a954d17-89a0-4c5a-a0dc-ee8d4645b044
-- title:
--   OBdd: ordered of edge
-- statement:
--   The OBdd construction uses the ordered of edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/eshelyaron/lean4-bdd/blob/89a95e2b6ff2873d8f4bfd704909fe58f5b0472b/Bdd/Basic.lean#L608-L612
-- source:
--   https://github.com/eshelyaron/lean4-bdd/blob/89a95e2b6ff2873d8f4bfd704909fe58f5b0472b/Bdd/Basic.lean#L608-L612

import Mathlib.Data.Fintype.Sum
import Init.Data.ToString.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Linarith
import Definitions.hex_eb.hex_5b.Def_Bdd_Nary
import Definitions.hex_54.hex_a8.Def_Bdd_DecisionTree
import Definitions.hex_1c.hex_88.Def_Bdd_Basic
set_option autoImplicit true
open Pointer
open Bdd
attribute [local instance_reducible] OBdd Bdd.Ordered

theorem OBdd.ordered_of_edge {O : OBdd n m} {h : O.1.heap = v} {r : O.1.root = q} (p) : Edge v q p → Bdd.Ordered {heap := v, root := p} := by sorry
