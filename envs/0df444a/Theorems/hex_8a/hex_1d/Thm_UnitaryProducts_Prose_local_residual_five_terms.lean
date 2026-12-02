-- Prove2me | Theorems.hex_8a.hex_1d.Thm_UnitaryProducts_Prose_local_residual_five_terms
-- name    : UnitaryProducts.Prose.local_residual_five_terms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:35.284161+00:00
-- url     : https://prove2.me/theorems/8a1d5117-69dc-5839-8dd2-d47000269adb
-- title:
--   Prose: local residual five terms
-- statement:
--   Section 4.1: the five terms in the displayed residual, before choosing the correction.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean#L40-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/SyncSteps.lean#L40-L50

module
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.local_residual_five_terms {K Kd : ℝ → 𝕄} {τ : ℝ} (Y Yd : 𝕄)
    (hd : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt K (Kd s) s)
    (hi : IntervalIntegrable Kd volume 0 τ) :
    K τ - K 0 - Yd - I • (K τ * Y - Y * K 0) =
      τ • Kd 0 - Yd - I • (K 0 * Y - Y * K 0) +
        (∫ s in (0 : ℝ)..τ, Kd s - Kd 0) - I • ((K τ - K 0) * Y) := by sorry
