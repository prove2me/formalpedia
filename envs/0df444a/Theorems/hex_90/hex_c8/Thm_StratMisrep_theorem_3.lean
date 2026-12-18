-- Prove2me | Theorems.hex_90.hex_c8.Thm_StratMisrep_theorem_3
-- name    : StratMisrep.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:08.875321+00:00
-- url     : https://prove2.me/theorems/90c846ee-7949-51b6-9392-f058fcbc31b7
-- title:
--   Theorem 3 — non-convergence in payoffs: $V_\alpha(Q_{\alpha,n})/V_\alpha(Q_{E,n})\ge\delta>1$ for large $n$
-- statement:
--   Let $k = 1$. Under Assumption 1, for every $\alpha \in (0,1)$ and every sufficiently small $\epsilon > 0$ there are $N_{F,\epsilon} \in \mathbb N_+$ and $\delta > 1$ such that for every $n > N_{F,\epsilon}$ the principal's payoff in the optimal contest is at least $\delta$ times her payoff in the winner-take-all contest: $V_\alpha(Q_{\alpha,n}) / V_\alpha(Q_{E,n}) \ge \delta > 1$.
--
--   Differences from the source:
--   - reading: for any sufficiently small ϵ > 0 → ∃ ϵ̄ > 0, ∀ ϵ ∈ (0, ϵ̄), ∃ N ∈ ℕ₊, ∃ δ > 1, ∀ n > N; reason: the quantifier made explicit; ϵ indexes N_{F,ϵ} and δ only
--   - reading: V_α(Q_{α,n}), the principal's payoff in the optimal contest → the value V̂_α of (P̂_α) with n agents and k = 1; reason: the payoff of an optimal contest is the value of the program (p. 34 bounds it below by a feasible contest)
--   - encoding: V_α(Q_{α,n}) / V_α(Q_{E,n}) ≥ δ, Obj_α summed over n agents → δ · V_α(Q_{E,n}) ≤ V̂_α, both on the single-agent scale; reason: V_α(Q_{E,n}) > 0 (α > 0, θ̄ > 0, U_{E,n} ≥ 0), so the two forms are equivalent; a common factor n leaves the ratio unchanged
--   - reading: (P̂_α): Q is monotone and feasible → Q : Θ → [0,1] monotone satisfying the cumulative constraint (ĉIF) for the Q_E of (n, k); reason: the paper uses (ĉIF) in every proof and states (p. 12, Lemma 5 quoted from Che et al. 2013) that for monotone symmetric allocations interim feasibility is equivalent to (ĉIF)
--   - reading: U′(θ) with footnote 7's convention (any subgradient, or the left and right derivative) → U′ ∈ [0, η] as U nondecreasing and η-Lipschitz on Θ; every pointwise statement about U′(θ) as one about the right derivative (HasDerivWithinAt U c (Ici θ) θ); reason: footnote 7 allows the one-sided derivatives; the right derivative is what the proofs use (p. 23, types θ′ ∈ (θ, s))
--   - encoding: Assumption 1: f(θ) ∈ [β̲₁, β̄₁] and f′(θ) ≥ −β₂ on [θ̲, θ̄] → Assumption1 D β̲₁ β̄₁ β₂: positive constants, the density bounds at every θ ∈ Θ, and a derivative of f within Θ at every θ ∈ Θ that is ≥ −β₂; reason: the derivative of f on the closed interval is one-sided at the endpoints
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Theorem 3, p. 16

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7b.hex_ac.Def_StratMisrep_Valpha
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

namespace StratMisrep

/-- **Theorem 3 (non-convergence in payoffs)** (arXiv:2603.04173v1, Theorem 3, p. 16). Let
`k = 1`. Under Assumption 1, for every `α ∈ (0, 1)` and every sufficiently small `ϵ > 0` there are
`N_{F,ϵ} ∈ ℕ₊` and `δ > 1` such that for every `n > N_{F,ϵ}` the principal's payoff in the optimal
contest is at least `δ` times her payoff in the winner-take-all contest:
`V_α(Q_{α,n}) / V_α(Q_{E,n}) ≥ δ > 1`.

**Formalization Note** `V_α(Q_{α,n})` is the value `V̂_α` of `(P̂_α)` with `n` agents; both values
are on the single-agent scale (`Obj_α / n`), which leaves the ratio unchanged. The ratio
inequality is written `δ · V_α(Q_{E,n}) ≤ V̂_α`, equivalent since `V_α(Q_{E,n}) > 0`. -/
theorem theorem_3 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (b1lo b1hi b2 : ℝ)
    (hA : Assumption1 D b1lo b1hi b2) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ εbar > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) εbar, ∃ N : ℕ, 0 < N ∧ ∃ δ : ℝ, 1 < δ ∧
      ∀ n : ℕ, N < n → δ * Valpha D η α n 1 (QE D n 1) ≤ Vhat D η α n 1 := by sorry

end StratMisrep
