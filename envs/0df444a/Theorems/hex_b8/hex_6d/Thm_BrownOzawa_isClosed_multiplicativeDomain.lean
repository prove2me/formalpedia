-- Prove2me | Theorems.hex_b8.hex_6d.Thm_BrownOzawa_isClosed_multiplicativeDomain
-- name    : BrownOzawa.isClosed_multiplicativeDomain
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:01:31.998136+00:00
-- url     : https://prove2.me/theorems/b86d0b1e-d0fc-596d-8711-2d9efdfc7e7e
-- title:
--   Proposition 1.5.7 (3) — the multiplicative domain $A_\varphi$ is norm closed, hence a C$^*$-subalgebra
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $H$ a complex Hilbert space and $\varphi\colon A\to\mathbb B(H)$ a completely positive map with $\|\varphi(1)\|\le1$. The multiplicative domain
--   $$A_\varphi=\{a\in A:\ \varphi(a^*a)=\varphi(a)^*\varphi(a)\ \text{and}\ \varphi(aa^*)=\varphi(a)\varphi(a)^*\}$$
--   is a closed subset of $A$.
--
--   Since $A_\varphi$ is a $*$-subalgebra (this is built into the definition `multiplicativeDomain`), closedness shows that $A_\varphi$ is a C$^*$-subalgebra of $A$, which is Proposition 1.5.7 (3).
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. Here $B=\mathbb B(H)$ and contractivity is $\|\varphi(1)\|\le1$. The subalgebra is non-unital as a structure, although it contains $1$ when $\varphi$ is unital.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.5.7 (3) and Definition 1.5.8, p. 12. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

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

theorem BrownOzawa.isClosed_multiplicativeDomain :
    IsClosed (multiplicativeDomain φ hφ : Set A) := by sorry
