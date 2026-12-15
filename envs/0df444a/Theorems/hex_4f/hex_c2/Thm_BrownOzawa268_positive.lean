-- Prove2me | Theorems.hex_4f.hex_c2.Thm_BrownOzawa268_positive
-- name    : BrownOzawa268.positive
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:44.253306+00:00
-- url     : https://prove2.me/theorems/4fc2ce45-3016-5d35-b4fe-751fabfaf6e5
-- title:
--   The overlap function of a finite set is positive definite
-- statement:
--   Let $G$ be a group (no topology; a discrete group). For a finite $F \subseteq G$ let $\varphi_F(g) = |F \cap gF| / |F|$ (`overlap F`). Then $\varphi_F$ is positive definite. `PositiveDefinite u` means that for every $n$ and $g_1, \dots, g_n \in G$ the matrix $\bigl(u(g_i^{-1} g_j)\bigr)_{i,j}$ is positive semidefinite.
--
--   _Role:_ the positive definite functions in Theorem 2.6.8 (Følner condition implies approximation by positive definite functions).
--
--   Source: N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 2.6.8. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008, Theorem 2.6.8

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Definitions.hex_8e.hex_68.Def_BrownOzawa_BrownOzawa268

open BrownOzawa268
open scoped ComplexOrder Matrix Classical
open Finset Filter Topology
variable {G : Type*} [Group G]

theorem BrownOzawa268.positive (F : Finset G) : PositiveDefinite (overlap F) := by sorry
