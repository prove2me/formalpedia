-- Prove2me | Theorems.hex_c8.hex_cc.Thm_BrownOzawa268_folner_to_positive_definite
-- name    : BrownOzawa268.folner_to_positive_definite
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:43.895752+00:00
-- url     : https://prove2.me/theorems/c8cccf18-1282-5965-b9c3-678510ce0c0d
-- title:
--   Følner implies a sequence of positive definite functions tending to 1 (countable groups)
-- statement:
--   Let $G$ be a countable group satisfying the Følner condition. $G$ satisfies the (one-sided) Følner condition `Folner G`: for every finite $E \subseteq G$ and $\varepsilon > 0$ there is a nonempty finite $F \subseteq G$ with $|F \setminus gF| < \varepsilon |F|$ for all $g \in E$. Then there are $u_n : G \to \mathbb{C}$ ($n \in \mathbb{N}$), each with $u_n(1) = 1$, finite support and positive definite, such that $u_n(g) \to 1$ for every $g \in G$. `PositiveDefinite u` means that for every $n$ and $g_1, \dots, g_n \in G$ the matrix $\bigl(u(g_i^{-1} g_j)\bigr)_{i,j}$ is positive semidefinite.
--
--   _Role:_ Theorem 2.6.8 (Følner condition implies approximation by positive definite functions), sequence form.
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

theorem BrownOzawa268.folner_to_positive_definite [Countable G] (h : Folner G) :
    ∃ u : ℕ → G → ℂ, (∀ n, u n 1 = 1 ∧ (Function.support (u n)).Finite ∧
      PositiveDefinite (u n)) ∧ ∀ g, Tendsto (fun n => u n g) atTop (𝓝 1) := by sorry
