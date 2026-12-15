-- Prove2me | Theorems.hex_5f.hex_61.Thm_BrownOzawa41_bimodule
-- name    : BrownOzawa41.bimodule
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:51.032671+00:00
-- url     : https://prove2.me/theorems/5f616a0a-2318-5090-b066-e1fef747a911
-- title:
--   The expectation is A-bimodular on the skew group ring
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity. For $x \in A[G]$ and $a, b \in A$: $E(a u_1 \cdot x \cdot b u_1) = a\, E(x)\, b$.
--
--   _Role:_ Section 4.1 (the canonical conditional expectation on a discrete crossed product).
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

theorem BrownOzawa41.bimodule (x : SkewMonoidAlgebra A G) (a b : A) :
    expect (single 1 a * x * single 1 b) = a * expect x * b := by sorry
