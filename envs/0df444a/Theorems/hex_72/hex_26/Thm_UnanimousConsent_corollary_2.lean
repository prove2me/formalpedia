-- Prove2me | Theorems.hex_72.hex_26.Thm_UnanimousConsent_corollary_2
-- name    : UnanimousConsent.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:47.148823+00:00
-- url     : https://prove2.me/theorems/722638a1-0a34-5291-97bb-94be47b5813b
-- title:
--   Corollary 2 — lowering the principal's payoff on the null states of an optimal set weakly raises her optimal value
-- statement:
--   **Corollary 2.** The principal may benefit from reduced payoffs in some states. Formally, let $E=\{u,v\}$ and $\tilde E=\{\tilde u,\tilde v\}$ satisfy $v=\tilde v$. If $\tilde u(\theta)\le u(\theta)$ for $\theta\in\Theta_0^*(E)$ and $\tilde u(\theta)=u(\theta)$ for $\theta\in\Theta_1^*(E)$, then $U(\tilde E)\ge U(E)$.
--
--   Here $\Theta_1^*(E)$ is a solution of Problem (P\*) in $E$, $\Theta_0^*(E)=\Theta\setminus\Theta_1^*(E)$, $\tilde E$ shares $G$, $F$, $\Lambda$ and $v$ with $E$, and both satisfy the standing assumptions.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - reading: Θ*₁(E), "the proposal states of an optimal deterministic binary test" → any solution Θ₁ of (P*) in E (the statement holds for each); reason: Theorem 2: optimal deterministic binary tests are (P*) solutions
--   - reading: an environment is {u, v} → Ẽ = E with u replaced by ũ (same G, F, Λ, v); reason: G and F are fixed throughout the paper
--   - encoding: U(E), the payoff under the optimal test → the supremum of J over (P*)-feasible sets; reason: equal to the optimal value of Problem (P) by Theorem 2
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Corollary 2, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar

open MeasureTheory Set

namespace UnanimousConsent

/-- **Corollary 2** (arXiv:2405.18521v3, p. 13). The principal may benefit from reduced payoffs in
some states: let `E = {u, v}` and `Ẽ = {ũ, v}` (same `G`, `F`, `Λ` and agent payoff). If
`ũ(θ) ≤ u(θ)` for `θ ∈ Θ₀*(E)` and `ũ(θ) = u(θ)` for `θ ∈ Θ₁*(E)`, for a solution `Θ₁*(E)` of
Problem (P*) in `E`, then `U(Ẽ) ≥ U(E)`. -/
theorem corollary_2 (E : Env) (hE : E.Standing) (ut : ℝ → ℝ)
    (hEt : ({ E with u := ut } : Env).Standing) (Θ₁ : Set ℝ) (hΘ₁ : E.SolvesPStar Θ₁)
    (hle : ∀ θ ∈ stateSpace \ Θ₁, ut θ ≤ E.u θ) (heq : ∀ θ ∈ Θ₁, ut θ = E.u θ) :
    E.optValue ≤ ({ E with u := ut } : Env).optValue := by sorry

end UnanimousConsent
