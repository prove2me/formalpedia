-- Prove2me | Theorems.hex_8b.hex_98.Thm_UnitaryProducts_PaperProof_uniform_boundary_endpoints
-- name    : UnitaryProducts.PaperProof.uniform_boundary_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:33.978706+00:00
-- url     : https://prove2.me/theorems/8b98c69b-59e7-516e-ae61-0031a1e0c493
-- title:
--   Paper Proof: uniform boundary endpoints
-- statement:
--   The boundary estimate retaining the actual derivatives at the two endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformComparison.lean#L165-L198
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformComparison.lean#L165-L198

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.uniform_boundary_endpoints [NeZero d] {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 0 < N) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w) :
    let Yr := allSampleCorrectorFamily T N H Hd hH
    let Δ := fun j : ℕ ↦ Yr j (-(1 / 2)) - Yr (j - 1) (1 / 2)
    let Yb := fun s ↦ frameOp ((T / N) • H s) (Hd s)
    let sigma := ∑ j ∈ Finset.Icc 1 N, ‖Yb ((j : ℝ) / N) - Yb (((j : ℝ) - 1) / N)‖
    let c₀ := frameBound w - frameBound (w / 2) / 2
    ‖Yr 0 0‖ + ‖Yr N 0‖ + ∑ j ∈ Finset.Icc 1 N, ‖Δ j‖ ≤
      T / (N : ℝ) ^ 2 * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) + sigma) := by sorry
