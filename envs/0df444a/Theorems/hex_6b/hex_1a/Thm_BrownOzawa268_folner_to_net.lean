-- Prove2me | Theorems.hex_6b.hex_1a.Thm_BrownOzawa268_folner_to_net
-- name    : BrownOzawa268.folner_to_net
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:42.372472+00:00
-- url     : https://prove2.me/theorems/6b1a4c34-8df7-5d71-9a1a-c13fd313117b
-- title:
--   Følner implies a net of positive definite functions tending to 1
-- statement:
--   Let $G$ be a group (no topology; a discrete group). Assume $G$ satisfies the (one-sided) Følner condition `Folner G`: for every finite $E \subseteq G$ and $\varepsilon > 0$ there is a nonempty finite $F \subseteq G$ with $|F \setminus gF| < \varepsilon |F|$ for all $g \in E$. Then there is a net $(u_i)$, indexed by pairs (finite subset of $G$, $n \in \mathbb{N}$) ordered coordinatewise, with each $u_i(1) = 1$, $u_i$ finitely supported and positive definite, and $u_i(g) \to 1$ for every $g \in G$. `PositiveDefinite u` means that for every $n$ and $g_1, \dots, g_n \in G$ the matrix $\bigl(u(g_i^{-1} g_j)\bigr)_{i,j}$ is positive semidefinite.
--
--   _Role:_ Theorem 2.6.8 (Følner condition implies approximation by positive definite functions), for arbitrary discrete groups.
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

theorem BrownOzawa268.folner_to_net (h : Folner G) :
    ∃ u : (Finset G × ℕ) → G → ℂ,
      (∀ i, u i 1 = 1 ∧ (Function.support (u i)).Finite ∧ PositiveDefinite (u i)) ∧
      ∀ g, Tendsto (fun i => u i g) atTop (𝓝 1) := by sorry
