-- Prove2me | Theorems.hex_ae.hex_db.Thm_PersuadeLearn_corollary_1
-- name    : PersuadeLearn.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:01:24.281603+00:00
-- url     : https://prove2.me/theorems/aedbf086-f968-560d-bf49-97950023edba
-- title:
--   Corollary 1 — greedy is optimal from every initial law in Δ*(Γ)
-- statement:
--   Let $\sigma$ represent the random walk on $\Gamma$, $X_1\sim\mu$ for a probability measure $\mu\in\Delta^*(\Gamma)$, and $w_t=\delta^t$ with $0<\delta\le1/D(\Gamma)$. For every horizon $T\in\mathbb N\cup\{\infty\}$, a greedy stopping rule exists and every greedy rule is optimal for the sender.
--
--   Differences from the source:
--   - generalization: D(Γ) of (5) after renaming indices so that l ∈ (z_0, z_1] → index-free D(Γ): supremum over j with j − 1 ∈ Z and z_j < l, in [1, ∞]; reason: under the normalization j ≤ 0 ⟺ z_j < l, so it is the paper's D; grids without points on both sides of l are also covered
--   - reading: empty supremum in (5) (e.g. a = 0) → D = 1; reason: the supremum is empty there; D ≥ 1 is stated on p. 19
--   - encoding: δ ≤ 1/D(Γ), δ > 0 → 0 < δ and ENNReal.ofReal δ ≤ D(Γ)⁻¹ with D(Γ) ∈ [1, ∞]; reason: no junk value for an unbounded supremum
--   - encoding: random-walk kernel σ defined on Γ → any probability kernel on [0,1] with the random-walk values on Γ (IsMarkovKernel σ also as an instance, implied, to form the path law); reason: the walk never leaves Γ, so nothing depends on the values off Γ
--   - encoding: E[X_t | τ = t] ≥ l (and = l in Definition 3) → E[X_t ; τ = t] ≥ l·P(τ = t) (resp. =), so periods with P(τ = t) = 0 are allowed; reason: the conditional expectation is undefined on null events; Appendix C treats ν_t = 0 as an interval step
--   - encoding: martingale X with kernels σ_t and randomized stopping rules τ_t(x_1,…,x_t) → path law built by Ionescu–Tulcea from X_1 ∼ μ_1 and σ_t; τ_t a measurable [0,1]-valued function of the path depending only on X_1,…,X_t; P(τ = t) and the law of X_t on {τ = t} via the survival product; reason: same objects; the joint law of (τ, X) is determined by the hazards τ_t
--   - reading: X_1 ∼ Δ*(Γ) → X_1 ∼ μ for a probability measure μ ∈ Δ*(Γ); no condition E[X_1] ≤ l; reason: Section 4.2.1 mentions E[X_1] ≤ l but the corollary does not assume it
--   - reading: "the greedy policy is optimal" → a greedy rule exists and every greedy rule attains V*; reason: as in Theorem 2
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Corollary 1, p. 22 (PDF 22)

import Mathlib
import Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
import Definitions.hex_95.hex_b3.Def_PersuadeLearn_GridD
import Definitions.hex_45.hex_29.Def_PersuadeLearn_DeltaStar

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Corollary 1 (arXiv:2407.13964v1, Corollary 1, p. 22 (PDF 22)). If the sender's private
information follows the random walk on the grid `Γ` with initial distribution
`X_1 ∼ μ ∈ Δ*(Γ)` and her discount factor satisfies `δ ≤ 1/D` (weights `w_t = δ^t`), then the
greedy policy is optimal: a greedy stopping rule exists, and every greedy rule attains `V*`, for
every horizon `T` finite or infinite.

**Formalization Note.** `X_1 ∼ Δ*(Γ)` means `X_1 ∼ μ` for a probability measure `μ ∈ Δ*(Γ)`;
no condition `E[X_1] ≤ l` is imposed (the corollary does not assume it). `δ > 0` and
`δ ≤ 1/D(Γ)` as in Lemma 12. The instance `IsMarkovKernel σ` (implied by `hσ`) is needed to form
the path law. -/
theorem corollary_1 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (Γ : Grid) (hΓ : Γ.WF)
    (σ : Kernel Belief Belief) [IsMarkovKernel σ] (hσ : IsRandomWalkKernel Γ σ)
    (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁] (hμ : DeltaStar Γ μ₁) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : ENNReal.ofReal δ ≤ (gridD Γ l)⁻¹) (T : ℕ∞) :
    (∃ τ, IsGreedyRule l μ₁ (fun _ => σ) T τ) ∧
      ∀ τ, IsGreedyRule l μ₁ (fun _ => σ) T τ →
        IsOptimalRule l μ₁ (fun _ => σ) T (fun t => δ ^ t) τ := by sorry

end PersuadeLearn
