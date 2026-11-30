-- Prove2me | Theorems.hex_98.hex_07.Thm_SumProduct_unitLattice_unitBox_eq_zero
-- name    : SumProduct.unitLattice_unitBox_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T00:58:40.045101+00:00
-- url     : https://prove2.me/theorems/98077455-ec84-4478-b349-b47a14643303
-- title:
--   Sum Product: unit Lattice unit Box eq zero
-- statement:
--   A unit-lattice point in `unitBox(2/5)` is `0`: the unit it comes from has every
--   `|log w(v)| ≤ 2/5 < log φ`, hence is `±1` by `unit_separation` (Lemma 3.6).
--
--   Source: https://github.com/mathlib-initiative/sum_product/blob/80e4127a67742659d521466204c6d2d7e0ca2b3f/SumProduct/MultiplicativeCount.lean#L255-L283
-- source:
--   https://github.com/mathlib-initiative/sum_product/blob/80e4127a67742659d521466204c6d2d7e0ca2b3f/SumProduct/MultiplicativeCount.lean#L255-L283

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_0a.hex_44.Def_SumProduct_Blichfeldt
import Definitions.hex_65.hex_0c.Def_SumProduct_UnitSeparation
import Definitions.hex_e1.hex_b5.Def_SumProduct_GoldenRatio
import Definitions.hex_19.hex_6b.Def_SumProduct_CubeSectionHensley
import Definitions.hex_99.hex_51.Def_SumProduct_MultiplicativeCount
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
open scoped Classical
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
  NumberField.InfinitePlace Real

theorem SumProduct.unitLattice_unitBox_eq_zero {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {p : logSpace K}
    (hp : p ∈ unitLattice K) (hp2 : p ∈ unitBox K (2 / 5)) : p = 0 := by sorry
