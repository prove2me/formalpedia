-- Prove2me | Theorems.hex_6f.hex_8a.Thm_QuadraticNormSquare_isSquare_norm_iff
-- name    : QuadraticNormSquare.isSquare_norm_iff
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T16:27:11.913763+00:00
-- url     : https://prove2.me/theorems/6f8ac9e0-b838-56e0-a50b-b295db583ec3
-- title:
--   Square norms in quadratic algebras
-- statement:
--   Let $K$ be a field of characteristic different from two, let $d\in K^\times$, and take $A=K[\omega]/(\omega^2-d)$. For any $z\in A$, its norm is a square in $K$ if and only if $z=\delta\beta^2$ for some $\delta\in K^\times$ and $\beta\in A$. The same statement applies when the quadratic algebra is split.
-- source:
--   The scalar-shift proof of square norm descent in Lean handoff P8, generalized from the quadratic field there to any quadratic algebra with nonzero parameter over a field of characteristic different from two.

import Mathlib

theorem QuadraticNormSquare.isSquare_norm_iff {K : Type*} [Field K] (d : K) (hd : d ≠ 0) (h₂ : (2 : K) ≠ 0)
    (z : QuadraticAlgebra K d 0) :
    IsSquare z.norm ↔
      ∃ δ : K, δ ≠ 0 ∧ ∃ β : QuadraticAlgebra K d 0,
        z = algebraMap K (QuadraticAlgebra K d 0) δ * β ^ 2 := by sorry
