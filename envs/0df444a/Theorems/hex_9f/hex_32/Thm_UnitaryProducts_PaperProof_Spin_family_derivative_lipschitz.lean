-- Prove2me | Theorems.hex_9f.hex_32.Thm_UnitaryProducts_PaperProof_Spin_family_derivative_lipschitz
-- name    : UnitaryProducts.PaperProof.Spin.family_derivative_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:37.302305+00:00
-- url     : https://prove2.me/theorems/9f323633-1aa8-5402-96b7-47604307858f
-- title:
--   Spin: family derivative lipschitz
-- statement:
--   The derivative of the spin schedule has Lipschitz constant ωθ²/2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L853-L863
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L853-L863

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

theorem UnitaryProducts.PaperProof.Spin.family_derivative_lipschitz {ω : ℝ} (hω : 0 ≤ ω) (θ s t : ℝ) :
    ‖familySlope ω θ t - familySlope ω θ s‖ ≤ ω * θ ^ 2 / 2 * |t - s| := by sorry
