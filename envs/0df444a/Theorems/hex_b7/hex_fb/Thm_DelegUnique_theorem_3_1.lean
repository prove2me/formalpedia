-- Prove2me | Theorems.hex_b7.hex_fb.Thm_DelegUnique_theorem_3_1
-- name    : DelegUnique.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:16.494083+00:00
-- url     : https://prove2.me/theorems/b7fbd335-7db2-5dd6-a1f5-bb0e20718c8f
-- title:
--   Theorem 3.1 — a game has a unique IRCP iff it is affinely equivalent to an enforcement game
-- statement:
--   For every finite game $G$: $\mathrm{IRCP}(G)$ is a singleton if and only if $G$ is affinely equivalent to an enforcement game ($v_i(a) = \gamma_i(u_i(a) + \beta_i)$, $\gamma_i > 0$, $\beta_i \in \mathbb R$). The IRCP level is the max over mixed own strategies of the min over pure opponents' profiles. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Theorem 3.1, p. 13; proof pp. 13–14

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **Theorem 3.1** (arXiv:2602.21470v1, p. 13; proof pp. 13–14). A finite game `G` has a unique
IRCP (`IRCP(G)` is a singleton) if and only if `G` is affinely equivalent to an enforcement game. -/
theorem theorem_3_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    (∃ μ : (∀ i, A i) → ℝ, IRCP u = {μ}) ↔
      ∃ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i), IsEnforcementGame v aStar ∧ AffEquiv u v := by sorry

end DelegUnique
