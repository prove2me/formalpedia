-- Prove2me | Theorems.hex_5c.hex_ee.Thm_SubspaceTheorem_span_singleton_ne_top_rat
-- name    : SubspaceTheorem.span_singleton_ne_top_rat
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T10:13:42.703012+00:00
-- url     : https://prove2.me/theorems/5ceebeef-3b22-5de5-b203-9351ee1e66e5
-- title:
--   Span of a Nonzero Rational Vector is a Proper Submodule
-- statement:
--   Let $n \ge 2$ and let $\mathbf{v} \in \mathbb{Q}^n$ be a nonzero vector. Then the $\mathbb{Q}$-linear span $\mathbb{Q}\mathbf{v} = \{\lambda\mathbf{v} \mid \lambda \in \mathbb{Q}\}$ is a proper submodule of $\mathbb{Q}^n$ (not equal to the whole space).
--
--   This building block is used to place small-height integer solutions into a finite collection $T$ of proper subspaces: for any nonzero $\mathbf{x} \in \mathbb{Z}^n$ of small norm, the span $\mathbb{Q}\mathbf{x}$ is proper (since $n \ge 2$ ensures the span of one vector cannot fill $n$-dimensional space), so it is a valid element of the target finset $T$ in the Subspace Theorem.
--
--   **Formalization Note** Proper subspaces of $\mathbb{Q}^n$ are modeled as submodules `V : Submodule ℚ (Fin n → ℚ)` with `V ≠ ⊤`. The span `Submodule.span ℚ {v}` has rank at most $1$, while the ambient module `Fin n → ℚ` with $n \ge 2$ has rank $n \ge 2$, so they cannot be equal.
-- source:
--   Standard linear algebra; lemma used in the small-height case of Schmidt's Subspace Theorem.

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace SubspaceTheorem

theorem span_singleton_ne_top_rat
    (n : ℕ) (hn : 2 ≤ n)
    (v : Fin n → ℚ) (hv : v ≠ 0) :
    Submodule.span ℚ {v} ≠ ⊤ := by sorry

end SubspaceTheorem
