-- Prove2me | Theorems.hex_5d.hex_72.Thm_BrownOzawa_IsOperatorSystem_norm_eq_map_one
-- name    : BrownOzawa.IsOperatorSystem.norm_eq_map_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:54:30.640746+00:00
-- url     : https://prove2.me/theorems/5d72d307-2a55-5c71-ab06-d0591aaea51c
-- title:
--   Lemma 1.5.15 — a positive functional on an operator system has norm $\psi(1)$
-- statement:
--   Let $A$ be a unital C$^*$-algebra and $E\subseteq A$ an operator system: a complex subspace with $1\in E$ and $x^*\in E$ for $x\in E$. Let $\psi\colon E\to\mathbb C$ be a bounded linear functional that is positive, i.e. $\psi(x)\ge0$ whenever $x\in E$ is positive in $A$. Then
--   $$\|\psi\|=\psi(1).$$
--
--   **Formalization Note** $E$ is a `Submodule ℂ A` with `IsOperatorSystem E`, and $\psi$ is a continuous linear map `E →L[ℂ] ℂ`. The equality is stated in $\mathbb C$ (`(‖ψ‖ : ℂ) = ψ hE.one`), with the order on $\mathbb C$ from `ComplexOrder`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Lemma 1.5.15, p. 16. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_48.hex_5c.Def_BrownOzawa_OperatorSystem
import Mathlib

open scoped ComplexOrder CStarAlgebra MatrixOrder
open Complex

noncomputable section

section
open BrownOzawa

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section
open BrownOzawa.IsOperatorSystem

variable {E : Submodule ℂ A} (hE : IsOperatorSystem E)

section

variable {ψ : E →ₗ[ℂ] ℂ} (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x)
include hE hψ

end

theorem BrownOzawa.IsOperatorSystem.norm_eq_map_one (ψ : E →L[ℂ] ℂ) (hψ : ∀ x : E, 0 ≤ (x : A) → 0 ≤ ψ x) :
    (‖ψ‖ : ℂ) = ψ hE.one := by sorry
