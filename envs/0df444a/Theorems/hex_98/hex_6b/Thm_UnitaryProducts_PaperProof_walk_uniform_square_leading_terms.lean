-- Prove2me | Theorems.hex_98.hex_6b.Thm_UnitaryProducts_PaperProof_walk_uniform_square_leading_terms
-- name    : UnitaryProducts.PaperProof.walk_uniform_square_leading_terms
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:46.338477+00:00
-- url     : https://prove2.me/theorems/986ba787-fdb0-5a87-8edf-584ef9f3ee0b
-- title:
--   Paper Proof: walk uniform square leading terms
-- statement:
--   Section 4, the walk comparison (`thm:unit-steps-walk`) proof, last paragraph: with `w = 2π - θ`,
--   `π² - w²/4 = (θ/2)(2π - θ/2) ∼ πθ`; as `θ → 0`, `1/(24cos²(w/4))` is of order `θ⁻²`, and `c₁S²` and
--   `η` are asymptotic to `(π/2)/θ³` and `4/θ³`. The functions `N` and `S` are exactly the paper's
--   series and continuous-extension sine quotient.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L119-L165
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean#L119-L165

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.walk_uniform_square_leading_terms :
    let N : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    let S : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (x / 2) / Real.sin (x / 2)
    (∀ θ : ℝ, π ^ 2 - (2 * π - θ) ^ 2 / 4 = (θ / 2) * (2 * π - θ / 2)) ∧
    Tendsto (fun θ ↦ (π ^ 2 - (2 * π - θ) ^ 2 / 4) / θ) (𝓝[>] 0) (𝓝 π) ∧
    Tendsto (fun θ ↦ θ ^ 2 * (1 / (24 * Real.cos ((2 * π - θ) / 4) ^ 2))) (𝓝[>] 0)
      (𝓝 (2 / 3)) ∧
    Tendsto (fun θ ↦ θ ^ 3 * (((N (2 * π - θ) - N ((2 * π - θ) / 2) / 2) / 4 + 1 / 64) *
      S (2 * π - θ) ^ 2)) (𝓝[>] 0) (𝓝 (π / 2)) ∧
    Tendsto (fun θ ↦ θ ^ 3 * ((1 + S (2 * π - θ)) /
      (2 * (π ^ 2 - (2 * π - θ) ^ 2 / 4) * Real.cos ((2 * π - θ) / 4)))) (𝓝[>] 0) (𝓝 4) := by sorry
