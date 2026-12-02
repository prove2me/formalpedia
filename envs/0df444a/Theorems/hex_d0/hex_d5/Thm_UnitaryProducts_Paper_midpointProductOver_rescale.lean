-- Prove2me | Theorems.hex_d0.hex_d5.Thm_UnitaryProducts_Paper_midpointProductOver_rescale
-- name    : UnitaryProducts.Paper.midpointProductOver_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:03.602952+00:00
-- url     : https://prove2.me/theorems/d0d52ed7-9302-518a-94a6-499a00ab96e7
-- title:
--   Paper: midpoint Product Over rescale
-- statement:
--   Supports the substitution $t=Ts$ in §3: the midpoint product of $t\mapsto A(t/T)$ on the
--   checkpoints $Ts_j$ is the midpoint product of $A$ over time $T$ on the checkpoints $s_j$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L83-L88
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L83-L88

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

theorem UnitaryProducts.Paper.midpointProductOver_rescale (A : ℝ → 𝕄) {T : ℝ} (hT : T ≠ 0) (n : ℕ) (s : ℕ → ℝ) :
    midpointProduct (fun t ↦ A (t / T)) n (fun j ↦ T * s j) = midpointProductOver A T n s := by sorry
