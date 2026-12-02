-- Prove2me | Theorems.hex_d1.hex_06.Thm_UnitaryProducts_Paper_midpointProductOver_eq
-- name    : UnitaryProducts.Paper.midpointProductOver_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:25.713498+00:00
-- url     : https://prove2.me/theorems/d1060da7-a6b8-53f3-b521-18f932694912
-- title:
--   Paper: midpoint Product Over eq
-- statement:
--   Supports **Definition 3.5**: the midpoint product over time $T$ is the ordered product of the
--   factors $e^{-i(Ts_{j+1}-Ts_j)A(s_{j+1/2})}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L71-L78
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L71-L78

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.midpointProductOver_eq (A : ℝ → 𝕄) (T : ℝ) (n : ℕ) (s : ℕ → ℝ) :
    midpointProductOver A T n s = UnitaryProducts.pieceProduct
      (UnitaryProducts.scheduleDuration (fun j ↦ T * s j) n)
      (fun j ↦ A ((s j + s (j + 1)) / 2)) n := by sorry
