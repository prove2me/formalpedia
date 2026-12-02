-- Prove2me | Theorems.hex_cd.hex_73.Thm_UnitaryProducts_PaperProof_linear_coefficient_le_of_quadratic_error
-- name    : UnitaryProducts.PaperProof.linear_coefficient_le_of_quadratic_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:44.51316+00:00
-- url     : https://prove2.me/theorems/cd738157-6739-5e66-849f-194e688e5d27
-- title:
--   Paper Proof: linear coefficient le of quadratic error
-- statement:
--   A quadratic remainder cannot reduce a linear endpoint coefficient.
--   This is applied to the spin error after multiplication by the runtime.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L133-L151
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L133-L151

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.linear_coefficient_le_of_quadratic_error {E : ℝ → ℝ} {ω c K a : ℝ}
    (hω : 0 < ω)
    (hlim : Tendsto (fun θ : ℝ ↦ E θ / (ω * |θ|)) (𝓝[≠] 0) (𝓝 a))
    (hbound : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), E θ ≤ c * ω * |θ| + K * θ ^ 2) : a ≤ c := by sorry
