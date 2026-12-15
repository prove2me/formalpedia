-- Prove2me | Theorems.hex_d9.hex_e5.Thm_BrownOzawa_stinespring_unique
-- name    : BrownOzawa.stinespring_unique
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:54:00.145929+00:00
-- url     : https://prove2.me/theorems/d9e57d55-5761-5c44-95b3-7cf1a4d17243
-- title:
--   Remarks 1.5.5 — minimal Stinespring dilations are unitarily equivalent
-- statement:
--   Let $A$ be a unital C$^*$-algebra and $H,K_1,K_2$ complex Hilbert spaces. For $i=1,2$ let $\pi_i\colon A\to\mathbb B(K_i)$ be a unital $*$-representation and $V_i\colon H\to K_i$ a bounded operator, and suppose that
--
--   1. $V_1^*\pi_1(a)V_1=V_2^*\pi_2(a)V_2$ for every $a\in A$ (both are Stinespring dilations of the same map $\varphi(a)=V_i^*\pi_i(a)V_i$), and
--   2. each dilation is minimal: the vectors $\pi_i(a)V_i\xi$ ($a\in A$, $\xi\in H$) span a dense subspace of $K_i$.
--
--   Then there is a unitary $U\colon K_1\to K_2$ with
--   $$UV_1=V_2\qquad\text{and}\qquad U\pi_1(a)=\pi_2(a)U\quad\text{for every }a\in A.$$
--
--   So a minimal Stinespring dilation is unique up to unitary equivalence.
--
--   **Formalization Note** The unitary is a `LinearIsometryEquiv` (`K₁ ≃ₗᵢ[ℂ] K₂`). Only the equality of compressions is assumed, so the completely positive map does not appear.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Remarks 1.5.5, p. 11. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_40.hex_f7.Def_BrownOzawa_StinespringUnique
import Mathlib

open scoped InnerProductSpace
open ContinuousLinearMap

noncomputable section

section
open BrownOzawa

section
open BrownOzawa.StinespringUnique

universe u v w₁ w₂

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w₁} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)

variable {K₂ : Type w₂} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
variable {π V} {π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)} {V₂ : H →L[ℂ] K₂}

variable {h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂}
  {h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K)}
  {h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)}

end
open BrownOzawa.StinespringUnique

theorem BrownOzawa.stinespring_unique
    {A : Type*} [CStarAlgebra A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type*} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (V₁ : H →L[ℂ] K₁)
    (π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (V₂ : H →L[ℂ] K₂)
    (h : ∀ a, adjoint V₁ ∘L π₁ a ∘L V₁ = adjoint V₂ ∘L π₂ a ∘L V₂)
    (h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₁ p.1 (V₁ p.2)) : Set K₁))
    (h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)) :
    ∃ U : K₁ ≃ₗᵢ[ℂ] K₂, (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧ ∀ a w, U (π₁ a w) = π₂ a (U w) := by sorry
