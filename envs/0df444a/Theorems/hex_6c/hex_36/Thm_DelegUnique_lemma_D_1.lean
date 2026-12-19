-- Prove2me | Theorems.hex_6c.hex_36.Thm_DelegUnique_lemma_D_1
-- name    : DelegUnique.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:31.088107+00:00
-- url     : https://prove2.me/theorems/6c36adb5-80e6-55c6-b38e-7a30bcb614ba
-- title:
--   Lemma D.1 — affinely equivalent to an enforcement game iff a strict fractional GUE exists
-- statement:
--   A finite game $G$ is affinely equivalent to an enforcement game if and only if it admits a strict fractional GUE. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Lemma D.1, p. 42; proof pp. 42–43

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
import Definitions.hex_35.hex_bf.Def_DelegUnique_IsStrictFractionalGUE

namespace DelegUnique

/-- **Lemma D.1** (arXiv:2602.21470v1, p. 42; proof pp. 42–43). A finite game `G` is affinely
equivalent to an enforcement game if and only if it admits a strict fractional GUE. -/
theorem lemma_D_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    (∃ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i), IsEnforcementGame v aStar ∧ AffEquiv u v) ↔
      ∃ aStar : ∀ i, A i, IsStrictFractionalGUE u aStar := by sorry

end DelegUnique
