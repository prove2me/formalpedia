-- Prove2me | Theorems.hex_5c.hex_23.Thm_UnitaryProducts_PaperProof_Spin_unit_product_closed
-- name    : UnitaryProducts.PaperProof.Spin.unit_product_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:58.25718+00:00
-- url     : https://prove2.me/theorems/5c232c08-89a1-55f5-98c6-f04fcf426286
-- title:
--   Spin: unit product closed
-- statement:
--   The closed form of the unit-step product in the opening computation
--   of Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L315-L320
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L315-L320

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.unit_product_closed (ω θ : ℝ) {T : ℕ} (hT : 0 < T) :
    (unitProduct (family ω θ) T).1 = evol Z (θ / 2) *
      (evol Z (-(θ / (2 * T))) * evol X (ω / 2)) ^ T := by sorry
