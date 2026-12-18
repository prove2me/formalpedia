-- Prove2me | Theorems.hex_a4.hex_7b.Thm_IncompatRoI_theorem_1
-- name    : IncompatRoI.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:43.92849+00:00
-- url     : https://prove2.me/theorems/a47bcccc-a9ed-5fb4-994f-44c9115891c6
-- title:
--   Theorem 1 — $2R\le E\le 2nR/(1+R)$ for every finite family of channels
-- statement:
--   Let $\{\Lambda^{(i)}_{A\to B_i}\}_{i=1}^n$ be a set of quantum channels with a common input system $A$ and arbitrary finite-dimensional output systems $B_i$. Then
--   $$2R(\{\Lambda^{(i)}\}_{i=1}^n)\le E(\{\Lambda^{(i)}\}_{i=1}^n)\le\frac{2nR(\{\Lambda^{(i)}\}_{i=1}^n)}{1+R(\{\Lambda^{(i)}\}_{i=1}^n)},$$
--   where $R$ is the generalized robustness of incompatibility (Definition 2) and $E$ the minimum total diamond-norm error over all joint channels (Definition 3).
--
--   In particular, for any joint realization $\Theta_{A\to B_1B_2}$ of two channels, $2R(\Lambda,\Xi)\le\|\Lambda-\Theta^{(1)}\|_\diamond+\|\Xi-\Theta^{(2)}\|_\diamond$: the robustness of incompatibility lower-bounds the error tradeoff of every approximate joint realization.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: channels Λ^(i)_{A→B_i}, i = 1,…,n, and the composite system B_1⋯B_n → a `Fin n`-indexed family of linear maps into `Matrix (B i) (B i) ℂ`; B_1⋯B_n is the product type `(i : Fin n) → B i`; reason: the product of standard bases is the standard basis of the tensor product
--   - encoding: R and E defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
--   - generalization: a set of n channels (n ≥ 1) → every n ∈ ℕ, including n = 0; reason: for n = 0 every quantity is 0, so the statement at n ≥ 1 is exactly the source claim
-- source:
--   arXiv:2605.11924v3, Theorem 1, p. 5

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Theorem 1**, p. 5 (Eq. (3)). For channels `Λ^(i) : A → B_i`,
`i = 1, …, n`, with a common input `A`:
`2 R({Λ^(i)}) ≤ E({Λ^(i)}) ≤ 2n R({Λ^(i)}) / (1 + R({Λ^(i)}))`. -/
theorem theorem_1 {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) (hΛ : ∀ i, IsChannel (Λ i)) :
    2 * RoI Λ ≤ minTotalError Λ ∧
      minTotalError Λ ≤ 2 * (n : ℝ) * RoI Λ / (1 + RoI Λ) := by sorry

end IncompatRoI
