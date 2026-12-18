-- Prove2me | Theorems.hex_bf.hex_6c.Thm_ProperIsometry_matrix_algebras_of_proper_isometry
-- name    : ProperIsometry.matrix_algebras_of_proper_isometry
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:33:30.660892+00:00
-- url     : https://prove2.me/theorems/bf6c28fe-7e01-52da-b7fb-7ef947285767
-- title:
--   Isometric copies of matrix algebras from a proper isometry
-- statement:
--   Let $A$ be a unital complex $C^*$-algebra and let $v\in A$ satisfy $v^*v=1$ and $vv^*\ne 1$. For every $n\in\mathbb N$, there exists an isometric complex $*$-homomorphism
--   $$\varphi:M_n(\mathbb C)\longrightarrow A,\qquad
--   \varphi(I_n)=1-v^n(v^*)^n\ne 1.$$
--   Here the matrices carry the operator norm on Euclidean space. Thus the same proper isometry gives copies of matrix algebras of every finite size, with a prescribed image of the identity.
-- source:
--   Standard matrix-unit construction for a proper isometry. See S. Sundar, Notes on C*-algebras (2020), §3, p. 26, before Theorem 3.3, https://www.imsc.res.in/~ssundar/homepage/Notes_operator_algebras.pdf#page=26. AI-assisted Lean formalization of the finite matrix embeddings.

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Algebra.Star.BigOperators

open scoped Matrix.Norms.L2Operator

theorem ProperIsometry.matrix_algebras_of_proper_isometry {A : Type*} [CStarAlgebra A] {v : A}
    (hv : star v * v = 1) (hp : v * star v ≠ 1) (n : ℕ) :
    ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A,
      Isometry φ ∧ φ 1 = 1 - v^n * star (v^n) ∧ φ 1 ≠ 1 := by sorry
