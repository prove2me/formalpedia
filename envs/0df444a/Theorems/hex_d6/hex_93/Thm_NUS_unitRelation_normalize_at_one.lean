-- Prove2me | Theorems.hex_d6.hex_93.Thm_NUS_unitRelation_normalize_at_one
-- name    : NUS.unitRelation_normalize_at_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:22:12.045735+00:00
-- url     : https://prove2.me/theorems/d6933633-4ea7-418f-ab8f-d3028c48a9cc
-- title:
--   NUS: unit Relation normalize at one
-- statement:
--   A unit relation taking value one at `i` can be oriented with `i` as its positive
--   endpoint.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L94-L139
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L94-L139

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.unitRelation_normalize_at_one {V : Type*} [DecidableEq V]
    {w : V → ℤ} (i : V) (hu : IsUnitRelation w) (hi : w i = 1) :
    w = Pi.single i 1 ∨
      ∃ b, b ≠ i ∧ w = Pi.single i 1 - Pi.single b 1 := by sorry
