-- Prove2me | Theorems.hex_c8.hex_77.Thm_BrownOzawa_schwarz
-- name    : BrownOzawa.schwarz
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:00:33.814291+00:00
-- url     : https://prove2.me/theorems/c877d7a9-7a94-5c6d-9f6f-c0d4197d45fd
-- title:
--   Proposition 1.5.7 (1) — Schwarz inequality $\varphi(a)^*\varphi(a)\le\varphi(a^*a)$ for c.c.p. maps
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $H$ a complex Hilbert space and $\varphi\colon A\to\mathbb B(H)$ a completely positive map with $\|\varphi(1)\|\le1$. Then for every $a\in A$
--   $$\varphi(a)^*\varphi(a)\le\varphi(a^*a)$$
--   in the operator order of $\mathbb B(H)$.
--
--   The Schwarz inequality is the starting point for multiplicative domains: equality $\varphi(a^*a)=\varphi(a)^*\varphi(a)$ forces $\varphi$ to be multiplicative against $a$ (Proposition 1.5.7 (2)).
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. The book allows any C$^*$-algebra $B$ as codomain; here $B=\mathbb B(H)$. Contractivity is stated as $\|\varphi(1)\|\le1$, equivalent to $\|\varphi\|\le1$.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.5.7 (1), p. 12. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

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

theorem BrownOzawa.schwarz (hφ : ‖φ 1‖ ≤ 1) (a : A) : star (φ a) * φ a ≤ φ (star a * a) := by sorry
