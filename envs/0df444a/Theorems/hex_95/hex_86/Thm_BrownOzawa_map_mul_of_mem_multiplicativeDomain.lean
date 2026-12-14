-- Prove2me | Theorems.hex_95.hex_86.Thm_BrownOzawa_map_mul_of_mem_multiplicativeDomain
-- name    : BrownOzawa.map_mul_of_mem_multiplicativeDomain
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:01:01.432883+00:00
-- url     : https://prove2.me/theorems/95860a53-3e9d-5ec3-a8e2-bf7a664d7863
-- title:
--   Proposition 1.5.7 (2) — a c.c.p. map is multiplicative against elements of its multiplicative domain
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $H$ a complex Hilbert space and $\varphi\colon A\to\mathbb B(H)$ a completely positive map with $\|\varphi(1)\|\le1$, and let
--   $$A_\varphi=\{a\in A:\ \varphi(a^*a)=\varphi(a)^*\varphi(a)\ \text{and}\ \varphi(aa^*)=\varphi(a)\varphi(a)^*\}$$
--   be its multiplicative domain. If $a\in A_\varphi$ and $b\in A$, then
--   $$\varphi(ab)=\varphi(a)\varphi(b)\qquad\text{and}\qquad\varphi(ba)=\varphi(b)\varphi(a).$$
--
--   In particular $\varphi$ restricts to a $*$-homomorphism on $A_\varphi$, which is how multiplicative domains are used, for example for conditional expectations.
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. Here $B=\mathbb B(H)$ and contractivity is $\|\varphi(1)\|\le1$. $A_\varphi$ is `multiplicativeDomain φ hφ`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.5.7 (2) and the remark after Definition 1.5.8, p. 12. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_6f.hex_34.Def_BrownOzawa_Schwarz
import Mathlib

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open ContinuousLinearMap

noncomputable section

section
open BrownOzawa

section Contraction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

end Contraction

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (φ : A →CP (H →L[ℂ] H))

variable {φ}

variable (hφ : ‖φ 1‖ ≤ 1)
include hφ

theorem BrownOzawa.map_mul_of_mem_multiplicativeDomain {a b : A} (ha : a ∈ multiplicativeDomain φ hφ) :
    φ (a * b) = φ a * φ b ∧ φ (b * a) = φ b * φ a := by sorry
