-- Prove2me | Theorems.hex_a5.hex_02.Thm_UnitaryProducts_Paper_regulated_comp_mul
-- name    : UnitaryProducts.Paper.regulated_comp_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:10.551151+00:00
-- url     : https://prove2.me/theorems/a5020b22-f2de-5b30-a410-159a27c9cccb
-- title:
--   Paper: regulated comp mul
-- statement:
--   Supports the substitution $t=Ts$ in §3: a family regulated on $[a,b]$ stays regulated under
--   the linear change of variable $x\mapsto cx$, $c>0$, on $[a/c,b/c]$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L107-L116
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L107-L116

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

theorem UnitaryProducts.Paper.regulated_comp_mul {H : ℝ → 𝕄} {a b c : ℝ} (hc : 0 < c) (h : IsRegulated H a b) :
    IsRegulated (fun x ↦ H (c * x)) (a / c) (b / c) := by sorry
