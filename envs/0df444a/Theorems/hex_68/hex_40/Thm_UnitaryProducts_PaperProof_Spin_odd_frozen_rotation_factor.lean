-- Prove2me | Theorems.hex_68.hex_40.Thm_UnitaryProducts_PaperProof_Spin_odd_frozen_rotation_factor
-- name    : UnitaryProducts.PaperProof.Spin.odd_frozen_rotation_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:34.14541+00:00
-- url     : https://prove2.me/theorems/6840c441-f8df-57b0-bd1e-b2d149987b4e
-- title:
--   Spin: odd frozen rotation factor
-- statement:
--   The odd resonant phase factors out before expanding the residual
--   rotation, as in the first equality for the continuous factor in Example 5.2(i).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L991-L1001
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L991-L1001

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

theorem UnitaryProducts.PaperProof.Spin.odd_frozen_rotation_factor (β ζ : ℝ) (k : ℕ) :
    evol (xz (Real.cos β) (-Real.sin β)) (π * (2 * k + 1) / 2 + ζ) =
      (-I) ^ (2 * k + 1) •
        (xz (Real.cos β) (-Real.sin β) * evol (xz (Real.cos β) (-Real.sin β)) ζ) := by sorry
