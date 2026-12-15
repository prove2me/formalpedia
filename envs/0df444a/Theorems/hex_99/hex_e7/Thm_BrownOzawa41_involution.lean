-- Prove2me | Theorems.hex_99.hex_e7.Thm_BrownOzawa41_involution
-- name    : BrownOzawa41.involution
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:45.74133+00:00
-- url     : https://prove2.me/theorems/99e73192-f8e2-57e0-ba0a-37afa800ce87
-- title:
--   The crossed-product adjoint is an involution
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity. Assume the action commutes with the star: $(g \cdot a)^* = g \cdot a^*$ for all $g, a$. Then $(x^\dagger)^\dagger = x$ for every $x \in A[G]$.
--
--   _Role:_ part of the \*-algebra structure in Section 4.1 (the canonical conditional expectation on a discrete crossed product).
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Section 4.1. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Section 4.1

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.hex_93.hex_9c.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]

theorem BrownOzawa41.involution (hs : ∀ (g : G) (a : A), star (g • a) = g • star a)
    (x : SkewMonoidAlgebra A G) : adj (adj x) = x := by sorry
