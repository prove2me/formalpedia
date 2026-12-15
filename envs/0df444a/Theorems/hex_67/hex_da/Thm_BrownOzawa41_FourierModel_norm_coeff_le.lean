-- Prove2me | Theorems.hex_67.hex_da.Thm_BrownOzawa41_FourierModel_norm_coeff_le
-- name    : BrownOzawa41.FourierModel.norm_coeff_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:29:03.077265+00:00
-- url     : https://prove2.me/theorems/67da95e5-2418-58e6-97ad-0c53458e3a02
-- title:
--   Fourier coefficients are contractive
-- statement:
--   Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity. `M : FourierModel G A B` is an abstract completion of $A[G]$: a C\*-algebra $B$, a dense-range ring homomorphism $j : A[G] \to B$ with $j(x^\dagger) = j(x)^*$, and continuous linear maps $c_g : B \to A$ (Fourier coefficients) with $c_g(j(x)) = a_g$, the $g$-th coefficient of $x$. Then $E := c_1 : B \to A$. Nothing is assumed about positivity or faithfulness of $E$. Give $A$ and $B$ their C\*-algebra orders. Then $\|c_g(x)\| \le \|x\|$ for every $x \in B$ and $g \in G$; in particular $E$ is contractive.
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
variable {B : Type*} [CStarAlgebra B]
open BrownOzawa41.FourierModel
variable (M : FourierModel G A B)
variable [PartialOrder A] [StarOrderedRing A]
variable [PartialOrder B] [StarOrderedRing B]

theorem BrownOzawa41.FourierModel.norm_coeff_le (x : B) (g : G) : ‖M.c g x‖ ≤ ‖x‖ := by sorry
