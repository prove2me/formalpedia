-- Prove2me | Theorems.hex_6b.hex_02.Thm_WeilConjectures_PoincareDuality_FundSucc_isFinite_fromNormalization_prime
-- name    : WeilConjectures.PoincareDuality.FundSucc.isFinite_fromNormalization_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:48.795577+00:00
-- url     : https://prove2.me/theorems/6b0201e4-721a-5e2a-97c8-3b15f669db7e
-- title:
--   Normalization of schemes of finite type is finite
-- statement:
--   For $Y$ locally of finite type over a $k$-algebra of finite type and $f:X\to Y$ quasi-compact, quasi-separated and locally of finite type with $X$ reduced, the normalization of $Y$ in $X$ is finite over $Y$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.FundSucc.isFinite_fromNormalization_prime (k : Type) [Field k] (B : Type) [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of B))
    [LocallyOfFiniteType g] {X : Scheme.{0}} (f : X ⟶ Y) [IsReduced X] [LocallyOfFiniteType f]
    [QuasiCompact f] [QuasiSeparated f] : IsFinite f.fromNormalization := by sorry
