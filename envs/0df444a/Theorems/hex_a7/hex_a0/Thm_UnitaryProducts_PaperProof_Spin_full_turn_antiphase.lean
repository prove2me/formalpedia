-- Prove2me | Theorems.hex_a7.hex_a0.Thm_UnitaryProducts_PaperProof_Spin_full_turn_antiphase
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_antiphase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:39.616514+00:00
-- url     : https://prove2.me/theorems/a7a00d18-ae07-54b4-96e0-bc659a6bbcaa
-- title:
--   Spin: full turn antiphase
-- statement:
--   The final spin paragraph: for actual evolutions at θ=2π, their sums with
--   the rounded products tend to zero, and their distances tend to two.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinConsequences.lean#L49-L67
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinConsequences.lean#L49-L67

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_9d.hex_89.Def_UnitaryProducts_PaperProof_SpinConsequences
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Complex Real Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
open UnitaryProducts.PaperProof.Spin

theorem UnitaryProducts.PaperProof.Spin.full_turn_antiphase (U : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution
      (fun t ↦ family (2 * π) (2 * π) (t / T)) (U T) 0 T) :
    let V := fun T : ℕ ↦ evol (family (2 * π) (2 * π) 1) (1 / 2) *
      (unitProduct (family (2 * π) (2 * π)) T).1 *
      evol (family (2 * π) (2 * π) 0) (-(1 / 2))
    Tendsto (fun T ↦ U T T + V T) atTop (𝓝 0) ∧
      Tendsto (fun T ↦ ‖V T - U T T‖) atTop (𝓝 (2 : ℝ)) := by sorry
