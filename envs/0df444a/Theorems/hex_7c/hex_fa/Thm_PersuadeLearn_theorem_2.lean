-- Prove2me | Theorems.hex_7c.hex_fa.Thm_PersuadeLearn_theorem_2
-- name    : PersuadeLearn.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:30.168535+00:00
-- url     : https://prove2.me/theorems/7cfae046-4063-5c28-b7ac-cf1dc7bac4c1
-- title:
--   Theorem 2 — greedy is optimal for random walks when δ ≤ 1/D(Γ)
-- statement:
--   Let $\sigma$ represent the random walk on a grid $\Gamma$, let the sender's martingale start at a grid point ($X_1\sim\delta_{z_j}$, $\sigma_t=\sigma$), and let $w_t=\delta^t$ with $0<\delta\le1/D(\Gamma)$. For every horizon $T\in\mathbb N\cup\{\infty\}$, a greedy stopping rule exists, and every greedy rule is optimal: it satisfies (1) and its utility is at least that of every randomized, history-dependent stopping rule satisfying (1).
--
--   Differences from the source:
--   - generalization: D(Γ) of (5) after renaming indices so that l ∈ (z_0, z_1] → index-free D(Γ): supremum over j with j − 1 ∈ Z and z_j < l, in [1, ∞]; reason: under the normalization j ≤ 0 ⟺ z_j < l, so it is the paper's D; grids without points on both sides of l are also covered
--   - generalization: start z_j in the context π < l → any grid point z_j; reason: for z_j ≥ l the claim is immediate; the case z_j < l is included
--   - reading: empty supremum in (5) (e.g. a = 0) → D = 1; reason: the supremum is empty there; D ≥ 1 is stated on p. 19
--   - encoding: δ ≤ 1/D(Γ), δ > 0 → 0 < δ and ENNReal.ofReal δ ≤ D(Γ)⁻¹ with D(Γ) ∈ [1, ∞]; reason: no junk value for an unbounded supremum
--   - encoding: random-walk kernel σ defined on Γ → any probability kernel on [0,1] with the random-walk values on Γ (IsMarkovKernel σ also as an instance, implied, to form the path law); reason: the walk never leaves Γ, so nothing depends on the values off Γ
--   - encoding: E[X_t | τ = t] ≥ l (and = l in Definition 3) → E[X_t ; τ = t] ≥ l·P(τ = t) (resp. =), so periods with P(τ = t) = 0 are allowed; reason: the conditional expectation is undefined on null events; Appendix C treats ν_t = 0 as an interval step
--   - encoding: martingale X with kernels σ_t and randomized stopping rules τ_t(x_1,…,x_t) → path law built by Ionescu–Tulcea from X_1 ∼ μ_1 and σ_t; τ_t a measurable [0,1]-valued function of the path depending only on X_1,…,X_t; P(τ = t) and the law of X_t on {τ = t} via the survival product; reason: same objects; the joint law of (τ, X) is determined by the hazards τ_t
--   - reading: "the greedy policy is optimal" → a greedy rule exists and every greedy rule (Definition 2) attains V*; reason: the greedy policy is a.s. unique; existence keeps the claim non-vacuous
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Theorem 2, p. 19 (PDF 19)

import Mathlib
import Definitions.hex_5a.hex_95.Def_PersuadeLearn_Greedy
import Definitions.hex_95.hex_b3.Def_PersuadeLearn_GridD

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Theorem 2 (arXiv:2407.13964v1, Theorem 2, p. 19 (PDF 19)). For a sender whose martingale is a
random walk on a grid `Γ` (`X_0 = X_1 ∼ δ_{z_j}` for a grid point `z_j`, `σ_t = σ`) and
discounted utilities `w_t = δ^t` with `0 < δ ≤ 1/D(Γ)`, the greedy policy is optimal: a greedy
stopping rule exists, and every greedy rule attains `V*` over all randomized, history-dependent
stopping rules satisfying (1), for every finite horizon `T` and for `T = ∞`.

**Formalization Note.** `D(Γ)` is the index-free form of (5) (`gridD`), so no renaming
`l ∈ (z_0, z_1]` is assumed; for grids with points on both sides of `l` it is the paper's `D`.
The starting point `z_j` may lie on either side of `l` (for `z_j ≥ l` the claim is immediate).
The instance `IsMarkovKernel σ` (implied by `hσ`) is needed to form the path law. -/
theorem theorem_2 (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (Γ : Grid) (hΓ : Γ.WF)
    (σ : Kernel Belief Belief) [IsMarkovKernel σ] (hσ : IsRandomWalkKernel Γ σ) (j : ℤ)
    (hj : j ∈ Γ.idx) (δ : ℝ) (hδ0 : 0 < δ) (hδ : ENNReal.ofReal δ ≤ (gridD Γ l)⁻¹) (T : ℕ∞) :
    (∃ τ, IsGreedyRule l (Measure.dirac (Γ.z j)) (fun _ => σ) T τ) ∧
      ∀ τ, IsGreedyRule l (Measure.dirac (Γ.z j)) (fun _ => σ) T τ →
        IsOptimalRule l (Measure.dirac (Γ.z j)) (fun _ => σ) T (fun t => δ ^ t) τ := by sorry

end PersuadeLearn
