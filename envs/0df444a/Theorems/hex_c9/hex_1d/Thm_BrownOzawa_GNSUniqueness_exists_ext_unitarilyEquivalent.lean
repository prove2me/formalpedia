-- Prove2me | Theorems.hex_c9.hex_1d.Thm_BrownOzawa_GNSUniqueness_exists_ext_unitarilyEquivalent
-- name    : BrownOzawa.GNSUniqueness.exists_ext_unitarilyEquivalent
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:04:02.004246+00:00
-- url     : https://prove2.me/theorems/c91dd98f-3649-5e63-8efd-c4269a3decd3
-- title:
--   Proposition 1.2.3 — uniqueness of GNS representations: $\rho$ extends to $\pi\cong\pi_f$
-- statement:
--   Let $A$ be a unital C$^*$-algebra and $f$ a positive linear functional on $A$, with GNS space $L^2(A,f)$ and GNS representation $\pi_f$. Let $A_0\subseteq A$ be a norm-dense unital $*$-subalgebra, $H$ a complex Hilbert space, $\rho\colon A_0\to\mathbb B(H)$ a unital $*$-homomorphism and $v\in H$ such that
--
--   1. $f(x)=\langle\rho(x)v,v\rangle$ for every $x\in A_0$, and
--   2. $\rho(A_0)v$ is dense in $H$.
--
--   Then $\rho$ extends to a $*$-representation $\pi\colon A\to\mathbb B(H)$ with $f(a)=\langle\pi(a)v,v\rangle$ for all $a\in A$, and there is a unitary $U\colon L^2(A,f)\to H$ with
--   $$U\,\pi_f(a)=\pi(a)\,U\qquad\text{for every }a\in A.$$
--
--   So any cyclic representation reproducing $f$ on a dense subalgebra is the GNS representation of $f$, up to unitary equivalence.
--
--   **Formalization Note** The book takes $f$ a state and $v$ a unit vector; these normalizations are not needed and are dropped. The subalgebra $A_0$ and the homomorphism $\rho$ are taken unital (`StarSubalgebra`, `→⋆ₐ`). The hypotheses are bundled in `Hyp f ρ v`. The inner product $\langle\pi(a)v,v\rangle$ is Mathlib's `⟪v, π a v⟫_ℂ`, which is linear in the second slot. $L^2(A,f)$ and $\pi_f$ are Mathlib's `f.GNS` and `f.gnsStarAlgHom`.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Proposition 1.2.3, p. 3. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_17.hex_94.Def_BrownOzawa_GNSUniqueness
import Mathlib

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap UniformSpace

noncomputable section

section
open BrownOzawa.GNSUniqueness

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (f : A →ₚ[ℂ] ℂ) {A₀ : StarSubalgebra ℂ A} (ρ : A₀ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H)

variable {f ρ v}

theorem BrownOzawa.GNSUniqueness.exists_ext_unitarilyEquivalent (h : Hyp f ρ v) :
    ∃ π : A →⋆ₐ[ℂ] (H →L[ℂ] H), (∀ x : A₀, π x = ρ x) ∧ (∀ a, f a = ⟪v, π a v⟫_ℂ) ∧
      ∃ U : f.GNS ≃ₗᵢ[ℂ] H, ∀ a w, U (f.gnsStarAlgHom a w) = π a (U w) := by sorry
