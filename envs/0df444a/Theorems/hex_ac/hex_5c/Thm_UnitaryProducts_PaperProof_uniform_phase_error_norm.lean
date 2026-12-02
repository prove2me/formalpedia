-- Prove2me | Theorems.hex_ac.hex_5c.Thm_UnitaryProducts_PaperProof_uniform_phase_error_norm
-- name    : UnitaryProducts.PaperProof.uniform_phase_error_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:42.005035+00:00
-- url     : https://prove2.me/theorems/ac5c1b39-1ef0-583f-a2b5-7a4a8b63fb84
-- title:
--   Paper Proof: uniform phase error norm
-- statement:
--   Undoing the two endpoint phases preserves the error norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean#L56-L64
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedTransfer.lean#L56-L64

module
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory Complex
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.uniform_phase_error_norm (A₀ A₁ W X : 𝕄)
    (h₀ : A₀.IsHermitian) (h₁ : A₁.IsHermitian) (t : ℝ) :
    ‖W - evol A₁ (-t) * X * evol A₀ t‖ =
      ‖evol A₁ t * W * evol A₀ (-t) - X‖ := by sorry
