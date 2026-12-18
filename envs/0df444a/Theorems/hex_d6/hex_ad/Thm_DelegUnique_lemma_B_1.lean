-- Prove2me | Theorems.hex_d6.hex_ad.Thm_DelegUnique_lemma_B_1
-- name    : DelegUnique.lemma_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:19.154518+00:00
-- url     : https://prove2.me/theorems/d6ad8ec4-303b-5694-aba9-fbd1d39cf92d
-- title:
--   Lemma B.1 — a unique CCE is a quasi-strict Nash equilibrium
-- statement:
--   For every finite game $G$: if $\mathrm{CCE}(G) = \{\mu\}$, then $\mu = \nu_1 \times \cdots \times \nu_n$ for a quasi-strict Nash equilibrium $\nu$ (a Nash equilibrium at which every deviation outside the support is strictly worse). Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Lemma B.1, p. 37; proof pp. 37–38

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE

namespace DelegUnique

/-- **Lemma B.1** (arXiv:2602.21470v1, p. 37; proof pp. 37–38). A unique CCE is a quasi-strict Nash
equilibrium: if `CCE(G) = {μ}` then `μ = ν_1 × ⋯ × ν_n` for a quasi-strict Nash equilibrium `ν`. -/
theorem lemma_B_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (hμ : CCE u = {μ}) :
    ∃ ν : ∀ i, A i → ℝ, IsQuasiStrictNE u ν ∧ μ = productDist ν := by sorry

end DelegUnique
