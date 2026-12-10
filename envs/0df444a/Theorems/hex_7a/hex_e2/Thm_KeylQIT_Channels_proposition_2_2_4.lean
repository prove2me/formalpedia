-- Prove2me | Theorems.hex_7a.hex_e2.Thm_KeylQIT_Channels_proposition_2_2_4
-- name    : KeylQIT.Channels.proposition_2_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:43.594013+00:00
-- url     : https://prove2.me/theorems/7ae20979-3d8e-5434-be2f-60fc68411be7
-- title:
--   Proposition 2.2.4 — every state of $\mathcal C(X)\otimes\mathcal B$ is $\sum_{j\in X}\lambda_j\rho^{\mathcal A}_j\otimes\rho^{\mathcal B}_j$ with $\lambda_j>0$
-- statement:
--   Let $X$ be a finite set and $\mathcal B\subset B(K)$ an arbitrary observable algebra on a finite-dimensional Hilbert space $K$ (classical or quantum). Every state $\rho$ of the composite system $\mathcal C(X)\otimes\mathcal B$ has the form
--   $$\rho=\sum_{j\in X}\lambda_j\,\rho^{\mathcal A}_j\otimes\rho^{\mathcal B}_j\qquad(2.11)$$
--   with positive weights $\lambda_j>0$, states $\rho^{\mathcal A}_j$ of $\mathcal A=\mathcal C(X)$ and states $\rho^{\mathcal B}_j$ of $\mathcal B$. (Evaluating at $\mathbb 1$ gives $\sum_j\lambda_j=1$.)
--
--   Differences from the source:
--   - encoding: the composite algebra C(X) ⊗ B ⊂ B(ℂ^X ⊗ K) and its states → B-valued functions X → B, positive iff pointwise positive; states are positive normalized linear functionals on them; ρ^A ⊗ ρ^B is f ↦ Σ_x ρ^A(δ_x) ρ^B(f x); reason: the book identifies C(X) ⊗ B with operator-valued functions on X (p. 17); these are the block-diagonal operators, positive iff every block is; same instances
--   - encoding: an arbitrary observable algebra B ⊂ B(K) → B : StarSubalgebra ℂ (Matrix m m ℂ); reason: an observable algebra is a subspace containing 1 closed under products and adjoints (p. 11), closed automatically in finite dimension; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 2.2.4, p. 17

import Mathlib
import Definitions.hex_7f.hex_99.Def_KeylQIT_Channels_IsHybridState

open scoped Matrix ComplexOrder

namespace KeylQIT.Channels

/-- **Proposition 2.2.4**, Keyl, arXiv:quant-ph/0202122v1, p. 17. Let `X` be a finite set and
`B ⊂ B(K)` an arbitrary observable algebra. Every state `ρ` of the composite system
`C(X) ⊗ B` has the form `ρ = ∑_{j ∈ X} λ_j ρ^A_j ⊗ ρ^B_j` (2.11) with positive weights `λ_j > 0`,
states `ρ^A_j` of `C(X)` and states `ρ^B_j` of `B`. -/
theorem proposition_2_2_4 {X m : Type} [Fintype X] [DecidableEq X] [Fintype m] [DecidableEq m]
    (B : StarSubalgebra ℂ (Matrix m m ℂ)) (ρ : (X → B) →ₗ[ℂ] ℂ) (hρ : IsHybridState B ρ) :
    ∃ (lam : X → ℝ) (ρA : X → (X → ℂ) →ₗ[ℂ] ℂ) (ρB : X → (B →ₗ[ℂ] ℂ)),
      (∀ j, 0 < lam j) ∧ (∀ j, IsClassicalState (ρA j)) ∧ (∀ j, IsStateOn B (ρB j)) ∧
      ∀ f : X → B, ρ f = ∑ j, (lam j : ℂ) * productState B (ρA j) (ρB j) f := by sorry

end KeylQIT.Channels
