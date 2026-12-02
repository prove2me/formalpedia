-- Prove2me | Theorems.hex_52.hex_50.Thm_UnitaryProducts_PaperProof_endpoint_coefficient_optimal_time_first
-- name    : UnitaryProducts.PaperProof.endpoint_coefficient_optimal_time_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:41.522161+00:00
-- url     : https://prove2.me/theorems/5250a133-9324-50ee-81f8-98dc9534b2c7
-- title:
--   Paper Proof: endpoint coefficient optimal time first
-- statement:
--   The paper's order of limits: first take unbounded odd-resonant runtimes
--   in a uniform quadratic comparison with the axis distance, then let the
--   precession angle tend to zero, and finally use density and continuity in the
--   width. `E` is the runtime-scaled evolution error and `A` the runtime-scaled
--   axis distance. The two remainder constants are independent of runtime.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L159-L209
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L159-L209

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

theorem UnitaryProducts.PaperProof.endpoint_coefficient_optimal_time_first
    {E A : ℝ → ℕ → ℝ → ℝ} {w c : ℝ}
    (hw : 0 < w) (hw2 : w < 2 * π)
    (haxis : ∀ ω : ℝ, 0 < ω → ω < w → ∀ θ : ℝ,
      Tendsto (fun T : ℕ ↦ A ω T θ) atTop
        (𝓝 (|θ| * (1 / (2 * Real.sin (ω / 2)) - 1 / ω))))
    (herror : ∀ ω : ℝ, 0 < ω → ω < w →
      ∃ C : ℝ, ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ∀ T m : ℕ, 0 < T →
        (T : ℝ) * ω = (2 * m + 1) * π →
        |E ω T θ - A ω T θ| ≤ C * θ ^ 2)
    (hcomparison : ∀ ω : ℝ, 0 < ω → ω < w →
      ∃ K : ℝ, ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ∀ T m : ℕ, 0 < T →
        (T : ℝ) * ω = (2 * m + 1) * π →
        E ω T θ ≤ c * ω * |θ| + K * θ ^ 2) :
    1 / (2 * w * Real.sin (w / 2)) - 1 / w ^ 2 ≤ c := by sorry
