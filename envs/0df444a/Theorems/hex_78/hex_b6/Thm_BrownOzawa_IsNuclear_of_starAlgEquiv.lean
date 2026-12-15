-- Prove2me | Theorems.hex_78.hex_b6.Thm_BrownOzawa_IsNuclear_of_starAlgEquiv
-- name    : BrownOzawa.IsNuclear.of_starAlgEquiv
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T12:01:32.309849+00:00
-- url     : https://prove2.me/theorems/78b627a6-1373-52af-b2bd-6d8158db64fa
-- title:
--   Nuclearity is invariant under $*$-isomorphism
-- statement:
--   Let $A$ and $B$ be C$^*$-algebras and $e\colon A\to B$ a $*$-isomorphism. If $A$ is nuclear, then $B$ is nuclear.
--
--   **Formalization Note** Nuclear means `IsNuclear` (see the `BrownOzawa_Nuclear` definition bundle): the identity map is a point-norm limit of compositions $\psi\circ\varphi$ of completely positive contractions through matrix algebras $M_k(\mathbb C)$.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Chapter 2, nuclear maps and the completely positive approximation property. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_4b.hex_00.Def_BrownOzawa_NuclearConstructions
import Mathlib

open scoped ComplexOrder CStarAlgebra

noncomputable section

section
open BrownOzawa

section

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem BrownOzawa.IsNuclear.of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) (hA : IsNuclear A) : IsNuclear B := by sorry
