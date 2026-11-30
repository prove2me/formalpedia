-- Prove2me | Theorems.hex_d5.hex_67.Thm_HsVirial_bond_prod_of_subset_active
-- name    : HsVirial.bond_prod_of_subset_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:21.866425+00:00
-- url     : https://prove2.me/theorems/d5674024-b1ce-5627-99f3-89f38be9cd06
-- title:
--   Hs Virial: bond prod of subset active
-- statement:
--   The Hs Virial construction uses the bond prod of subset active property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L88-L101
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L88-L101

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
omit [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.bond_prod_of_subset_active {x : Sym2 V → Bool}
    {A : Finset (Sym2 V)} (hA : A ⊆ activeEdgeFinset x) :
    (∏ e ∈ A, bond x e) = matroidParitySign A.card := by sorry
