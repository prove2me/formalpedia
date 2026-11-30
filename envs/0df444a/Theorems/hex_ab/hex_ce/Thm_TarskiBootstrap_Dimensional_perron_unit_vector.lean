-- Prove2me | Theorems.hex_ab.hex_ce.Thm_TarskiBootstrap_Dimensional_perron_unit_vector
-- name    : TarskiBootstrap.Dimensional.perron_unit_vector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:47:01.962099+00:00
-- url     : https://prove2.me/theorems/abce7087-323a-4cad-a180-764b61a194ed
-- title:
--   Perron unit eigenvector of a nonnegative symmetric matrix
-- statement:
--   Let $S$ be a nonempty finite index set and let $\Gamma \in \mathbb R^{S\times S}$ be a real symmetric matrix with nonnegative entries. Then there exists a vector $v \in \mathbb R^S$ with nonnegative coordinates and Euclidean norm $1$ such that
--
--   $$
--   \Gamma v = \|\Gamma\|\, v,
--   $$
--
--   where $\|\Gamma\|$ is the operator norm of $\Gamma$ acting on Euclidean space $\ell^2(S)$.
--
--   This is the symmetric case of the Perron–Frobenius theorem, used in Section 3.2 of the source to choose the unit Perron vector $v$ and the rank-one projection $J = vv^\top$ in the tensor-sum adversary matrix.
--
--   **Formalization Note** The norm is the operator norm of `Matrix.toEuclideanCLM Γ`; nonemptiness of $S$ is needed since otherwise no unit vector exists.
-- source:
--   Li, Ma, Yang, Zhao, Bootstrapping Classical and Quantum Query Lower Bounds for Finding Tarski Fixed Points, arXiv:2610.16209 (STOC 2027 #6), Section 3.2, p. 12 (Perron–Frobenius step: nonnegative unit eigenvector v with Γ0 v = ‖Γ0‖ v)

import Mathlib

open scoped Matrix

namespace TarskiBootstrap.Dimensional

/-- Perron vector of a nonnegative real symmetric matrix: a nonnegative unit vector
attaining the operator norm as an eigenvalue (Section 3.2, p. 12). -/
theorem perron_unit_vector {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (Γ : Matrix S S ℝ) (hsymm : Γ.IsSymm) (hnonneg : ∀ f g, 0 ≤ Γ f g) :
    ∃ v : EuclideanSpace ℝ S, (∀ f, 0 ≤ v f) ∧ ‖v‖ = 1 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ • v := by sorry

end TarskiBootstrap.Dimensional
