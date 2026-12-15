-- Prove2me | Theorems.hex_db.hex_1e.Thm_BrownOzawa_arveson_extension
-- name    : BrownOzawa.arveson_extension
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T11:12:50.764981+00:00
-- url     : https://prove2.me/theorems/db1e7bae-d7b8-55b2-89e5-0f1de46b896c
-- title:
--   Theorem 1.6.1 — Arveson's extension theorem
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $E\subseteq A$ an operator system (a complex subspace with $1\in E$ and $x^*\in E$ for $x\in E$), $H$ a complex Hilbert space and $\varphi\colon E\to\mathbb B(H)$ a contractive completely positive linear map: $\|\varphi(x)\|\le\|x\|$ for $x\in E$, and for every $n$ and every $X=[x_{ij}]\in M_n(E)$ positive in $M_n(A)$, the matrix $[\varphi(x_{ij})]\in M_n(\mathbb B(H))$ is positive. Then there is a completely positive map $\Phi\colon A\to\mathbb B(H)$ with
--   $$\Phi|_E=\varphi\qquad\text{and}\qquad\|\Phi(a)\|\le\|a\|\ \text{for every }a\in A.$$
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. Complete positivity on $E$ is `IsCompletelyPositiveOnB φ` (see the definition bundle).
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Theorem 1.6.1. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_84.hex_7a.Def_BrownOzawa_Arveson
import Mathlib

open scoped ComplexOrder InnerProductSpace Topology CStarAlgebra
open ContinuousLinearMap Filter

noncomputable section

section
open BrownOzawa

section
open BrownOzawa.Arveson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section

variable (S : Finset H)

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {E : Submodule ℂ A}

end

end

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Submodule ℂ A}

section
open BrownOzawa.Arveson

variable {φ : E →ₗ[ℂ] (H →L[ℂ] H)}

variable (hE : IsOperatorSystem E) (hφ : IsCompletelyPositiveOnB φ)

variable (Ψ : Finset H → (A →CP (H →L[ℂ] H)))

variable (hΨ : ∀ (S : Finset H) (a : A), ‖Ψ S a‖ ≤ ‖a‖)

end

theorem BrownOzawa.arveson_extension (hE : IsOperatorSystem E) (φ : E →ₗ[ℂ] (H →L[ℂ] H))
    (hφ : IsCompletelyPositiveOnB φ) (hφ1 : ∀ x : E, ‖φ x‖ ≤ ‖(x : A)‖) :
    ∃ Φ : A →CP (H →L[ℂ] H), (∀ x : E, Φ x = φ x) ∧ ∀ a, ‖Φ a‖ ≤ ‖a‖ := by sorry
