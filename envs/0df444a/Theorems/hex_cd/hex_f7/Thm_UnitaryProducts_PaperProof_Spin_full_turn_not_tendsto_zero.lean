-- Prove2me | Theorems.hex_cd.hex_f7.Thm_UnitaryProducts_PaperProof_Spin_full_turn_not_tendsto_zero
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_not_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:29:22.433967+00:00
-- url     : https://prove2.me/theorems/cdf7ec42-b916-501e-a298-287b23cbcb72
-- title:
--   Spin: full turn not tendsto zero
-- statement:
--   The resonant width 2π cannot support a comparison bound decaying to zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinConsequences.lean#L89-L98
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinConsequences.lean#L89-L98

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

theorem UnitaryProducts.PaperProof.Spin.full_turn_not_tendsto_zero (U : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution
      (fun t ↦ family (2 * π) (2 * π) (t / T)) (U T) 0 T) :
    ¬ Tendsto (fun T : ℕ ↦
      ‖evol (family (2 * π) (2 * π) 1) (1 / 2) *
        (unitProduct (family (2 * π) (2 * π)) T).1 *
        evol (family (2 * π) (2 * π) 0) (-(1 / 2)) - U T T‖) atTop (𝓝 0) := by sorry
