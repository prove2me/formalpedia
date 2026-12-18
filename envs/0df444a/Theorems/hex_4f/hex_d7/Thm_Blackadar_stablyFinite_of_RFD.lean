-- Prove2me | Theorems.hex_4f.hex_d7.Thm_Blackadar_stablyFinite_of_RFD
-- name    : Blackadar.stablyFinite_of_RFD
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:52:45.837016+00:00
-- url     : https://prove2.me/theorems/4fd7d965-f7e8-5730-a277-fc52b9ce9e71
-- title:
--   Blackadar V.2.1.13 — Stable finiteness of residually finite-dimensional unital C*-algebras
-- statement:
--   Let $A$ be a unital complex $C^*$-algebra. Suppose that for each nonzero $a\in A$ there is a finite-dimensional complex $*$-representation $\pi$ with $\pi(a)\ne 0$. The representation need not preserve the identity.
--
--   Then $A$ is stably finite. In ring-theoretic terms, for every $n\in\mathbb N$ and all $X,Y\in M_n(A)$,
--   $$XY=I_n\quad\Longrightarrow\quad YX=I_n.$$
--   In particular, at every matrix size each isometry is unitary.
-- source:
--   Bruce Blackadar, Operator Algebras: Theory of C*-Algebras and von Neumann Algebras, Proposition V.2.1.13 and Definition V.2.1.10, p. 444, https://www.bruceblackadar.com/Mathematics/Cycr.pdf#page=452 . AI-assisted Lean formalization using finite matrix representations and one-sided inverses.

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Matrix.Composition

theorem Blackadar.stablyFinite_of_RFD {A : Type*} [CStarAlgebra A]
    (h : ∀ a : A, a ≠ 0 → ∃ (I : Type) (_ : Fintype I)
      (π : A →⋆ₙₐ[ℂ] Matrix I I ℂ), π a ≠ 0) :
    IsStablyFiniteRing A := by sorry
