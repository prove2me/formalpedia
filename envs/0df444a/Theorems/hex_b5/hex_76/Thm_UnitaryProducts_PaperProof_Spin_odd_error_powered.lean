-- Prove2me | Theorems.hex_b5.hex_76.Thm_UnitaryProducts_PaperProof_Spin_odd_error_powered
-- name    : UnitaryProducts.PaperProof.Spin.odd_error_powered
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:53.296402+00:00
-- url     : https://prove2.me/theorems/b5768bf2-b22b-5991-9bce-d9085a25d136
-- title:
--   Spin: odd error powered
-- statement:
--   The first line of the norm display in Example 5.2(i): after removing
--   the common rotating frame, both factors are powers of their Pauli axes.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1015-L1035
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1015-L1035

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

theorem UnitaryProducts.PaperProof.Spin.odd_error_powered (θ : ℝ) (k : ℕ) :
    let T : ℕ := 2 * k + 1
    let ζ := Real.sqrt (π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - π * T / 2
    let N := xz (Real.cos (θ / (2 * T))) (-Real.sin (θ / (2 * T)))
    let M := xz (Real.cos (Real.arctan (θ / (π * T))))
      (-Real.sin (Real.arctan (θ / (π * T))))
    ‖frameError π θ T‖ = ‖((-I) • N) ^ T - ((-I) • M) ^ T * evol M ζ‖ := by sorry
