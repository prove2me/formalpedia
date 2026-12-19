-- Prove2me | Theorems.hex_64.hex_91.Thm_DelegUnique_unique_ircp_iff_strict_fractional_gue
-- name    : DelegUnique.unique_ircp_iff_strict_fractional_gue
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:28.024961+00:00
-- url     : https://prove2.me/theorems/6491d9fe-7b7d-5593-b77b-f5b3ab3193ba
-- title:
--   Appendix D, p. 43 — a game has a unique IRCP iff it admits a strict fractional GUE
-- statement:
--   A finite game has a unique IRCP ($\mathrm{IRCP}(G)$ is a singleton) if and only if it admits a strict fractional GUE. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Appendix D, p. 43

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_35.hex_bf.Def_DelegUnique_IsStrictFractionalGUE

namespace DelegUnique

/-- **Unique IRCP iff strict fractional GUE** (arXiv:2602.21470v1, Appendix D, p. 43). A finite game
has a unique IRCP if and only if it admits a strict fractional GUE. -/
theorem unique_ircp_iff_strict_fractional_gue {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    (∃ μ : (∀ i, A i) → ℝ, IRCP u = {μ}) ↔ ∃ aStar : ∀ i, A i, IsStrictFractionalGUE u aStar := by sorry

end DelegUnique
