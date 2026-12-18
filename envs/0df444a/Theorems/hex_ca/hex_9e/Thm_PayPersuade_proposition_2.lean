-- Prove2me | Theorems.hex_ca.hex_9e.Thm_PayPersuade_proposition_2
-- name    : PayPersuade.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:46.875351+00:00
-- url     : https://prove2.me/theorems/ca9e4713-d416-5339-9622-85067a3d0284
-- title:
--   Proposition 2 — optimal earned autonomy, the exact value, and uniqueness of recommendations for α > 1/2 (corrected: θ̄ ≤ s)
-- statement:
--   In the manager–worker game (Θ = [θ̲, θ̄], A = [θ̲, αθ̄ + (1−α)s], α ∈ [1/2, 1), i.i.d. states), assume θ̄ ≤ s and let X be the rent function. Three conclusions hold. There is an optimal contract that displays earned autonomy (Definition 4). V*(μ₀, δ) = k s̄ − k/(1+k) E_{μ₀}[b(θ)²] − (1−δ)∫₀^k X(λ) dλ, where V* is measured after dropping from v the action-independent term −α(1−α)(θ−s)². If α > 1/2, then in every optimal contract Sender almost surely reveals the state and recommends a_τ = θ_τ + b(θ_τ)/(1+Λ_{τ+1}) in every period.
--
--   Differences from the source:
--   - correction: A = [θ̲, αθ̄ + β] with s ∈ ℝ arbitrary → adds θ̄ ≤ s; reason: Receiver's ideal action θ must lie in A (p. 16), which for A = [θ̲, αθ̄+β] is θ̄ ≤ αθ̄ + (1−α)s, i.e. θ̄ ≤ s; the proofs use it ("θ and θ + b(θ), both of which are in A", p. 47; "each recommendation lies between θτ and αθτ+β, hence in A", p. 48). Without it the earned-autonomy recommendation θ + b(θ)/(1+Λ) exceeds max A for θ near θ̄ (uniform prior, s < θ̄), so no contract displays earned autonomy. Excluded: s < θ̄
--   - reading: "drop from Sender's value the constant term independent of θ" (p. 16) → V*(μ₀, δ) + α(1−α)E_{μ₀}[(θ−s)²] equals the printed formula; reason: v = −(a−αθ−β)² − α(1−α)(θ−s)²; the dropped term does not depend on a (the page says "independent of θ", but the term that is dropped is the a-independent one); the printed value is the value for −(a−αθ−β)², as the δ = 0 check confirms
--   - encoding: "X(λ) be the unique solution" → X is any function satisfying the fixed-point equation at every λ ≥ 0; reason: the equation has exactly one solution for each λ, so the hypothesis pins X down
--   - encoding: A as a nonempty action set → an instance argument Nonempty A; reason: implied by θ̲ ≤ θ̄ ≤ s; needed for the model to typecheck
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Proposition 2, p. 17

import Definitions.hex_ff.hex_d6.Def_PayPersuade_Autonomy

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Proposition 2 (arXiv:2503.06007v6, p. 17). There is an optimal contract that displays earned
autonomy, and `V*(μ₀, δ) = k s̄ - k/(1+k) E_{μ₀}[b(θ)²] - (1 - δ) ∫₀ᵏ X(λ) dλ`, Sender's value being
measured after dropping the action-independent term `-α(1-α)(θ - s)²` of `v` (p. 16). Moreover, if
`α > 1/2`, in every optimal contract Sender almost surely reveals the state and recommends
`a_τ(·)` as in Definition 4 in every period. (Correction: `θ̄ ≤ s`, so that the recommendations of
Definition 4 lie in `A`.) -/
theorem proposition_2 {θlo θhi α s : ℝ}
    (E : Env (Set.Icc θlo θhi) (Set.Icc θlo (α * θhi + (1 - α) * s)) Unit)
    (μ₀ : Belief (Set.Icc θlo θhi)) (hA : IsAutonomy E μ₀)
    [Nonempty (Set.Icc θlo (α * θhi + (1 - α) * s))] (hs : θhi ≤ s)
    (X : ℝ → ℝ) (hX : IsRentFunction E μ₀ X) :
    (∃ σ : Contract E μ₀, Optimal σ ∧ EarnedAutonomy E μ₀ X σ) ∧
    Vstar E μ₀ + α * (1 - α) * ∫ θ, ((θ : ℝ) - s) ^ 2 ∂(μ₀ : Measure (Set.Icc θlo θhi)) =
      E.k * beliefVar μ₀ - E.k / (1 + E.k) * ∫ θ, wedge α s θ ^ 2 ∂(μ₀ : Measure (Set.Icc θlo θhi)) -
        (1 - E.δ) * ∫ lam in (0 : ℝ)..E.k, X lam ∧
    (1 / 2 < α → ∀ σ : Contract E μ₀, Optimal σ → RevealsAndRecommendsRatchet E μ₀ X σ) := by sorry

end PayPersuade
