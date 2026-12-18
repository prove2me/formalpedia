-- Prove2me | Theorems.hex_a7.hex_52.Thm_IncompatRoI_proposition_6
-- name    : IncompatRoI.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:01.719489+00:00
-- url     : https://prove2.me/theorems/a75204de-1df2-503b-9053-1f301a564114
-- title:
--   Proposition 6 — $2|R(\Lambda)-R(\Xi)|\le\sum_i\|\Lambda^{(i)}-\Xi^{(i)}\|_\diamond$
-- statement:
--   Let $\{\Lambda^{(i)}_{A\to B_i}\}_{i=1}^n$ and $\{\Xi^{(i)}_{A\to B_i}\}_{i=1}^n$ be families of quantum channels with the same input and output systems. Then
--   $$2\,\big|R(\{\Lambda^{(i)}\})-R(\{\Xi^{(i)}\})\big|\le\sum_{i=1}^n\big\|\Lambda^{(i)}-\Xi^{(i)}\big\|_\diamond.$$
--
--   The RoI is therefore Lipschitz continuous in the diamond norm; taking $\Xi$ compatible gives the lower bound of Theorem 1.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: channels Λ^(i)_{A→B_i}, i = 1,…,n, and the composite system B_1⋯B_n → a `Fin n`-indexed family of linear maps into `Matrix (B i) (B i) ℂ`; B_1⋯B_n is the product type `(i : Fin n) → B i`; reason: the product of standard bases is the standard basis of the tensor product
--   - encoding: R defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - generalization: a set of n channels (n ≥ 1) → every n ∈ ℕ, including n = 0; reason: for n = 0 every quantity is 0, so the statement at n ≥ 1 is exactly the source claim
-- source:
--   arXiv:2605.11924v3, Proposition 6, p. 22

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Proposition 6**, p. 22 (Eq. (E9)). For channel families
`Λ^(i), Ξ^(i) : A → B_i`: `2 |R({Λ^(i)}) - R({Ξ^(i)})| ≤ Σ_i ‖Λ^(i) - Ξ^(i)‖⋄`. -/
theorem proposition_6 {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (Λ Ξ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ))
    (hΛ : ∀ i, IsChannel (Λ i)) (hΞ : ∀ i, IsChannel (Ξ i)) :
    2 * |RoI Λ - RoI Ξ| ≤ ∑ i, diamondNorm (Λ i - Ξ i) := by sorry

end IncompatRoI
