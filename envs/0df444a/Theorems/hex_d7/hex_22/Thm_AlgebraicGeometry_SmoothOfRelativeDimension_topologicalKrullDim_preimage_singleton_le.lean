-- Prove2me | Theorems.hex_d7.hex_22.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_le
-- name    : AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:00.196712+00:00
-- url     : https://prove2.me/theorems/d722799c-3cba-4870-9a68-b8ac1f49541e
-- title:
--   Fibres of a smooth morphism of relative dimension $n$ have dimension at most $n$
-- statement:
--   Let $f:X\to Y$ be smooth of relative dimension $n$ and $y\in Y$. The topological Krull dimension of the fibre $f^{-1}(y)$ (as a subspace of $X$) is at most $n$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Definition 29.35.13 (tag 02G2), p. 70. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le
    {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [SmoothOfRelativeDimension n f] (y : ↥Y) :
    topologicalKrullDim ↥(f.base ⁻¹' {y}) ≤ n := by sorry
