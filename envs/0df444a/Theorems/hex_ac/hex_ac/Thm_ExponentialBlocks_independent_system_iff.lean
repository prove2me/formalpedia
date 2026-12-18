-- Prove2me | Theorems.hex_ac.hex_ac.Thm_ExponentialBlocks_independent_system_iff
-- name    : ExponentialBlocks.independent_system_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:08:38.742256+00:00
-- url     : https://prove2.me/theorems/acacb09b-9c0b-5b15-95c8-bbd9d0f359ca
-- title:
--   Simultaneous exponential zeros for independent polynomial systems
-- statement:
--   Let $(P_j)$ be a possibly infinite family of complex polynomials in pairs $(X_i,Y_i)$. For each $i$, at most one equation may use either member of the pair. Then a single $z$ solves $P_j(z,e^z)=0$ for every $j$ if and only if each $P_j$ individually has a zero $(x,y)$ with all $y_i\ne0$.
-- source:
--   Rasmus Østergaard and ChatGPT. AI-assisted Lean formalization expanding the one-variable argument at https://prove2.me/theorems/edc23048-e65d-5490-b2e6-da6cb1dbf875 . No priority claim.

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

theorem ExponentialBlocks.independent_system_iff {ι J : Type*} (P : J → MvPolynomial (ι ⊕ ι) ℂ)
    (hd : ∀ (i : ι) (a b : J),
      (Sum.inl i ∈ (P a).vars ∨ Sum.inr i ∈ (P a).vars) →
      (Sum.inl i ∈ (P b).vars ∨ Sum.inr i ∈ (P b).vars) → a = b) :
    (∃ z : ι → ℂ, ∀ j, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) (P j) = 0) ↔
    ∀ j, ∃ x y : ι → ℂ, (∀ i, y i ≠ 0) ∧ MvPolynomial.eval (Sum.elim x y) (P j) = 0 := by sorry
