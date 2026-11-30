-- Prove2me | Theorems.hex_5b.hex_05.Thm_NUS_ForestPivotPlan_no_child_of_maximal
-- name    : NUS.ForestPivotPlan.no_child_of_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:46.078461+00:00
-- url     : https://prove2.me/theorems/5b055ae0-c292-4d1c-8838-d425004338df
-- title:
--   Forest Pivot Plan: no child of maximal
-- statement:
--   A maximal active vertex is a leaf: no remaining pivot points toward it.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2733-L2740
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2733-L2740

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}

theorem NUS.ForestPivotPlan.no_child_of_maximal (plan : ForestPivotPlan st R) {w : V}
    (hv : ∀ u z, plan.parent u = some z →
      plan.rank (some u) ≤ plan.rank (some w)) (u : V) :
    plan.parent u ≠ some (some w) := by sorry
