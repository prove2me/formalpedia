-- Prove2me | Theorems.hex_9a.hex_05.Thm_NUS_ForestPivotPlan_ker_forestMap_eq_span_activeRows
-- name    : NUS.ForestPivotPlan.ker_forestMap_eq_span_activeRows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:59.314868+00:00
-- url     : https://prove2.me/theorems/9a050e2b-1ebc-4dce-96b9-1f91ca591ed4
-- title:
--   Forest Pivot Plan: ker forest Map eq span active Rows
-- statement:
--   Exact triangular generation of the forest kernel by the selected lattice rows.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3290-L3330
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3290-L3330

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

theorem NUS.ForestPivotPlan.ker_forestMap_eq_span_activeRows (plan : ForestPivotPlan st R) :
    LinearMap.ker plan.forestMap =
      Submodule.span ℤ (Set.range plan.activeRowCoords) := by sorry
