-- Prove2me | Theorems.hex_5b.hex_55.Thm_BrownOzawa_IsNuclear_prod
-- name    : BrownOzawa.IsNuclear.prod
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T12:02:37.544544+00:00
-- url     : https://prove2.me/theorems/5b55ffa4-2302-57ff-b941-76dde322e3c3
-- title:
--   The direct sum of two nuclear C$^*$-algebras is nuclear
-- statement:
--   Let $A$ and $B$ be nuclear C$^*$-algebras. Then the direct sum $A\oplus B$ is nuclear.
--
--   **Formalization Note** $A$ and $B$ need not be unital. $A\oplus B$ is the product `A × B`, a C$^*$-algebra with the max norm and componentwise order. Nuclear means `IsNuclear` (see the `BrownOzawa_Nuclear` definition bundle).
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Chapter 2, nuclear maps and the completely positive approximation property (direct sums). Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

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

end

section
open BrownOzawa.ProdSum

section

variable {A B X : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra X] [PartialOrder X] [StarOrderedRing X]

end

section

variable {k l : ℕ}

section

variable (p : CStarMatrix (Fin k) (Fin k) ℂ × CStarMatrix (Fin l) (Fin l) ℂ)

end

end

end
open ProdSum

theorem BrownOzawa.IsNuclear.prod {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsNuclear A) (hB : IsNuclear B) : IsNuclear (A × B) := by sorry
