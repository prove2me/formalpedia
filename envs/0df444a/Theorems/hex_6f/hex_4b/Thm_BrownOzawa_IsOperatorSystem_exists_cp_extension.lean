-- Prove2me | Theorems.hex_6f.hex_4b.Thm_BrownOzawa_IsOperatorSystem_exists_cp_extension
-- name    : BrownOzawa.IsOperatorSystem.exists_cp_extension
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:55:36.983126+00:00
-- url     : https://prove2.me/theorems/6f4b224d-5d54-58d5-8f8f-73eee563691e
-- title:
--   Corollary 1.5.16 — c.p. maps $E\to M_m(\mathbb C)$ extend to $A$
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $E\subseteq A$ an operator system and $\varphi\colon E\to M_m(\mathbb C)$ a completely positive linear map, meaning that for every $k$ and every $X=[x_{ij}]\in M_k(E)$ that is positive in $M_k(A)$, the matrix $[\varphi(x_{ij})]\in M_k(M_m(\mathbb C))$ is positive. Then there is a completely positive map $\Phi\colon A\to M_m(\mathbb C)$ with
--   $$\Phi(x)=\varphi(x)\qquad\text{for every }x\in E.$$
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$. Complete positivity on $E$ is `IsCompletelyPositiveOn φ` (see the definition bundle).
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Corollary 1.5.16, p. 17. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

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

section

variable {m : ℕ}
include hE

theorem BrownOzawa.IsOperatorSystem.exists_cp_extension (φ : E →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ)
    (hφ : IsCompletelyPositiveOn φ) :
    ∃ Φ : A →CP CStarMatrix (Fin m) (Fin m) ℂ, ∀ x : E, Φ x = φ x := by sorry
