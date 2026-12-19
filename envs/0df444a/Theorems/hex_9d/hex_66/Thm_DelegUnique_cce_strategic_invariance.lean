-- Prove2me | Theorems.hex_9d.hex_66.Thm_DelegUnique_cce_strategic_invariance
-- name    : DelegUnique.cce_strategic_invariance
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:32.661218+00:00
-- url     : https://prove2.me/theorems/9d66779e-1f01-59d1-9ea7-da2b845af9bf
-- title:
--   Section 4, p. 16 — CCE is invariant under strategic equivalence
-- statement:
--   For finite games $G = (A,u)$ and $H = (A,v)$ with $v_i(a_i, a_{-i}) = \gamma_i(u_i(a_i, a_{-i}) + \beta_i(a_{-i}))$, $\gamma_i > 0$, $\beta_i : A_{-i} \to \mathbb R$: $\mathrm{CCE}(G) = \mathrm{CCE}(H)$. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: β_i : A_{-i} → ℝ → β i a function of (j : {j // j ≠ i}) → A j; reason: A_{-i} = ∏_{j≠i} A_j literally
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, p. 16

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **CCE is invariant under strategic equivalence** (arXiv:2602.21470v1, Section 4, p. 16). If
`v_i(a_i, a_{-i}) = γ_i (u_i(a_i, a_{-i}) + β_i(a_{-i}))` with `γ_i > 0`, then `CCE(G) = CCE(H)`. -/
theorem cce_strategic_invariance {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u v : ι → (∀ i, A i) → ℝ) (h : StratEquiv u v) : CCE u = CCE v := by sorry

end DelegUnique
