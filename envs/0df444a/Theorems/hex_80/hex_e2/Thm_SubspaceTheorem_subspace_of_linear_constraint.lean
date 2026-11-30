-- Prove2me | Theorems.hex_80.hex_e2.Thm_SubspaceTheorem_subspace_of_linear_constraint
-- name    : SubspaceTheorem.subspace_of_linear_constraint
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T10:13:43.85881+00:00
-- url     : https://prove2.me/theorems/80e2daea-1e65-4d20-b89b-a3f991a45ada
-- title:
--   Kernel of a Nonzero Linear Functional is a Proper Submodule
-- statement:
--   Let $n \ge 1$ and let $\mathbf{a} = (a_1, \dots, a_n) \in \mathbb{Q}^n$ be a nonzero vector. Then the hyperplane $H_\mathbf{a} = \{\mathbf{x} \in \mathbb{Q}^n \mid a_1 x_1 + \cdots + a_n x_n = 0\}$ is a proper $\mathbb{Q}$-submodule of $\mathbb{Q}^n$, i.e. $H_\mathbf{a} \ne \mathbb{Q}^n$.
--
--   This is a basic result in linear algebra over fields: the kernel of any nonzero linear functional $f : \mathbb{Q}^n \to \mathbb{Q}$ is a proper subspace. It is used in the Subspace Theorem to show that the solution set of each linear constraint on integer vectors lies inside a proper rational subspace, and that the intersection of finitely many such constraints yields a proper subspace containing all qualifying solutions.
--
--   **Formalization Note** The linear functional $f$ is built as a `LinearMap` with `toFun := fun x => ∑ j, a j * x j` and the `ℚ`-linearity conditions checked by `simp` and `ring`. The kernel `LinearMap.ker f` is a `Submodule ℚ (Fin n → ℚ)`, and `≠ ⊤` asserts it is a proper subspace.
-- source:
--   Standard linear algebra; used in the Subspace Theorem literature to identify solution hyperplanes, e.g. Schmidt, Diophantine Approximation, Springer 1980, Chapter VI.

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false

namespace SubspaceTheorem

theorem subspace_of_linear_constraint
    (n : ℕ) (hn : 1 ≤ n)
    (a : Fin n → ℚ) (ha : a ≠ 0) :
    let f : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun x => ∑ j, a j * x j
        map_add' := fun x y => by simp [Finset.sum_add_distrib, mul_add]
        map_smul' := fun c x => by simp [Finset.mul_sum]; congr 1; ext j; ring }
    LinearMap.ker f ≠ ⊤ := by sorry

end SubspaceTheorem
