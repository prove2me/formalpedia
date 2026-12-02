-- Prove2me | Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale
-- name    : UnitaryProducts.Paper.regulated_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:16:28.066626+00:00
-- url     : https://prove2.me/theorems/da8b311c-3c96-5f8f-a1df-2aea996e0c5e
-- title:
--   Paper: regulated rescale
-- statement:
--   Supports the auxiliary integrated midpoint estimate: a regulated path on $[0,1]$ gives a
--   regulated family $t\mapsto H(t/T)$
--   on $[0,T]$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L122-L125
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L122-L125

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

theorem UnitaryProducts.Paper.regulated_rescale {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T) (h : IsRegulated H 0 1) :
    IsRegulated (fun t ↦ H (t / T)) 0 T := by sorry
