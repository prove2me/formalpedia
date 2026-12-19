-- Prove2me | Theorems.hex_a3.hex_26.Thm_PosNegVotes_theorem_9_generalized_thiele_not_ejpr
-- name    : PosNegVotes.theorem_9_generalized_thiele_not_ejpr
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:35:14.342475+00:00
-- url     : https://prove2.me/theorems/a3264dff-a1dd-579a-83bb-01a8a7e41e58
-- title:
--   Theorem 9 — no generalized Thiele rule with $f(z,s) < f(z,0)$ for some $(z,s)$ satisfies EJPR
-- statement:
--   Let $f : \mathbb N^2 \to \mathbb R$ satisfy $f(z, s) < f(z, 0)$ for some $(z, s) \in \mathbb N^2$. For every generalized Thiele rule $R$ induced by $f$ (any selection of an $f$-maximising committee on every election), there is an election $E$ such that $R(E)$ does not provide EJPR.
--
--   Differences from the source:
--   - encoding: a generalized Thiele rule induced by f → any family R of committees R(E) maximising the f-score on every election with voters Fin n and candidates Fin m, for all n, m; f curried; reason: every finite election is isomorphic to one on Fin n, Fin m; any tie-breaking
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, Theorem 9, PDF p. 17

import Mathlib
import Definitions.hex_c5.hex_fd.Def_PosNegVotes_GeneralizedThiele
import Definitions.hex_83.hex_35.Def_PosNegVotes_AsymmetricAxioms

namespace PosNegVotes

/-- **Theorem 9** (arXiv:2503.01985v2, PDF p. 17): no generalized Thiele rule induced by a scoring
function `f` such that `f(z, s) < f(z, 0)` for some `(z, s) ∈ ℕ²` satisfies EJPR.

**Formalization Note** A generalized Thiele rule induced by `f` is any resolute selection `R` of
`f`-maximising committees on every election (any tie-breaking); elections range over voters
`Fin n` and candidates `Fin m` for all `n, m`. No monotonicity or normalisation of `f` is
assumed. -/
theorem theorem_9_generalized_thiele_not_ejpr (f : ℕ → ℕ → ℝ) (hf : ∃ z s : ℕ, f z s < f z 0)
    (R : (n m : ℕ) → Election (Fin n) (Fin m) → Finset (Fin m))
    (hR : ∀ (n m : ℕ) (E : Election (Fin n) (Fin m)), E.IsGenThieleOutcome f (R n m E)) :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)), ¬ E.ProvidesEJPR (R n m E) := by sorry

end PosNegVotes
