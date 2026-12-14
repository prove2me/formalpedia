-- Prove2me | Theorems.hex_83.hex_f4.Thm_BrownOzawa_dense_span_rep_V
-- name    : BrownOzawa.dense_span_rep_V
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T21:59:21.720326+00:00
-- url     : https://prove2.me/theorems/83f4ce5d-474d-5286-bbc2-c1f35ebf8cd3
-- title:
--   Minimality of the Stinespring construction: $\pi(A)VH$ spans a dense subspace
-- statement:
--   Let $A$ be a unital C$^*$-algebra, $H$ a complex Hilbert space and $\varphi\colon A\to\mathbb B(H)$ a completely positive map, and let $(\pi,\widehat H,V)$ be the Stinespring dilation constructed in the definitions bundle: $\widehat H$ is the completion of $A\odot H$ for the form $\langle (a,\xi),(b,\eta)\rangle=\langle\xi,\varphi(a^*b)\eta\rangle$, $\pi(a)(b,\xi)^\wedge=(ab,\xi)^\wedge$ and $V\xi=(1,\xi)^\wedge$. Then
--   $$\overline{\operatorname{span}}\{\pi(a)V\xi:\ a\in A,\ \xi\in H\}=\widehat H .$$
--
--   So the constructed dilation is minimal in the sense of Remark 1.5.5, which is the condition under which Stinespring dilations are unique up to unitary equivalence.
--
--   **Formalization Note** Completely positive maps are Mathlib's `CompletelyPositiveMap` (`A →CP B`): $\varphi$ is linear and, for every $n$, the inflation $\varphi_n=\mathrm{id}_{M_n}\otimes\varphi$ sends positive elements of $M_n(A)$ (as `CStarMatrix`) to positive elements of $M_n(B)$.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Remark 1.5.5, p. 11 (minimality of the dilation constructed in the proof of Theorem 1.5.3). Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
import Mathlib

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open Complex ContinuousLinearMap UniformSpace Completion

noncomputable section

section
open BrownOzawa

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (φ : A →CP (H →L[ℂ] H))

section
open BrownOzawa.PreStinespring

variable {φ}

end

section
open BrownOzawa.PreStinespring

variable {φ}

end

open PreStinespring

theorem BrownOzawa.dense_span_rep_V :
    Dense (Submodule.span ℂ (Set.range fun p : A × H =>
      stinespringRep φ p.1 (stinespringV φ p.2)) : Set (Stinespring φ)) := by sorry
