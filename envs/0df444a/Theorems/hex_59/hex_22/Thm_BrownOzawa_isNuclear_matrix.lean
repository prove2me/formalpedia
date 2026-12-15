-- Prove2me | Theorems.hex_59.hex_22.Thm_BrownOzawa_isNuclear_matrix
-- name    : BrownOzawa.isNuclear_matrix
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:57:13.315005+00:00
-- url     : https://prove2.me/theorems/5922731a-d00c-5217-b64f-0f63ca1582f5
-- title:
--   Matrix algebras $M_n(\mathbb C)$ are nuclear
-- statement:
--   For every $n\in\mathbb N$ the matrix algebra $M_n(\mathbb C)$ is nuclear: its identity map is a point-norm limit of maps $\psi\circ\varphi$ with $\varphi\colon M_n(\mathbb C)\to M_k(\mathbb C)$ and $\psi\colon M_k(\mathbb C)\to M_n(\mathbb C)$ completely positive contractions.
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Chapter 2, nuclear maps and the completely positive approximation property. Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Mathlib

open scoped ComplexOrder CStarAlgebra

noncomputable section

section
open BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem BrownOzawa.isNuclear_matrix (n : ℕ) : IsNuclear (CStarMatrix (Fin n) (Fin n) ℂ) := by sorry
