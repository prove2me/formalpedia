-- Prove2me | Theorems.hex_91.hex_4a.Thm_UnitaryProducts_Prose_sharp_unit_step_exponentials
-- name    : UnitaryProducts.Prose.sharp_unit_step_exponentials
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:19.147472+00:00
-- url     : https://prove2.me/theorems/914a19b6-5275-5d4a-b1d5-8faeff42d8a8
-- title:
--   Prose: sharp unit step exponentials
-- statement:
--   Section 4.2, sharpness display: at unit steps the product has both displayed phase
--   forms, and the half-step-processed endpoint has phase `T/3-1/2`. Here the positive integer
--   `N` is the paper's `T`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L72-L100
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L72-L100

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.sharp_unit_step_exponentials {N : ℕ} (hN : 0 < N)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / N)) U 0 N) :
    (unitProduct sharpFamily N).1 = evol (Matrix.diagonal ![(1 : ℂ), -1])
      (∑ j ∈ Finset.range N, ((j : ℝ) / N)^2) ∧
    (unitProduct sharpFamily N).1 = evol (Matrix.diagonal ![(1 : ℂ), -1])
      (((N : ℝ) - 1) * (2 * N - 1) / (6 * N)) ∧
    evol (sharpFamily 1) (-(1 / 2)) * U N * evol (sharpFamily 0) (1 / 2) =
      evol (Matrix.diagonal ![(1 : ℂ), -1]) ((N : ℝ) / 3 - 1 / 2) := by sorry
