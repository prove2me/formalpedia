-- Prove2me | Theorems.hex_d4.hex_c5.Thm_UnitaryProducts_PaperProof_Spin_evolution_closed
-- name    : UnitaryProducts.PaperProof.Spin.evolution_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:56.988951+00:00
-- url     : https://prove2.me/theorems/d4c5c444-9633-5b9d-b283-27850e3097f9
-- title:
--   Spin: evolution closed
-- statement:
--   The continuous evolution has the first closed form in the opening computation of Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L418-L442
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L418-L442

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

theorem UnitaryProducts.PaperProof.Spin.evolution_closed (ω θ : ℝ) {T : ℕ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ family ω θ (t / T)) U 0 T) :
    U T = evol Z (θ / 2) * evol (((ω * T : ℝ) • X) - θ • Z) (1 / 2) := by sorry
