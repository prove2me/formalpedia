-- Prove2me | Theorems.hex_8f.hex_df.Thm_UnitaryProducts_Paper_evol_smul_eq
-- name    : UnitaryProducts.Paper.evol_smul_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:26:37.71593+00:00
-- url     : https://prove2.me/theorems/8fdf90ac-ef41-5a25-8caf-b8f584bd0e8d
-- title:
--   Paper: evol smul eq
-- statement:
--   Supports Definition 3.5: $e^{-iu(TX)}=e^{-i(Tu)X}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L49-L52
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L49-L52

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

theorem UnitaryProducts.Paper.evol_smul_eq (X : 𝕄) (T u : ℝ) :
    UnitaryProducts.evol (T • X) u = UnitaryProducts.evol X (T * u) := by sorry
