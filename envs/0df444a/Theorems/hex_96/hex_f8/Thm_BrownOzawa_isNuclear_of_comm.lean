-- Prove2me | Theorems.hex_96.hex_f8.Thm_BrownOzawa_isNuclear_of_comm
-- name    : BrownOzawa.isNuclear_of_comm
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T12:02:04.565512+00:00
-- url     : https://prove2.me/theorems/96f85bb2-3534-58e8-af18-e3a1428231c8
-- title:
--   Commutative unital C$^*$-algebras are nuclear
-- statement:
--   Every commutative unital C$^*$-algebra $A$ is nuclear.
--
--   **Formalization Note** $A$ is a `CommCStarAlgebra` with its C$^*$-algebra order. Nuclear means `IsNuclear` (see the `BrownOzawa_Nuclear` definition bundle).
-- source:
--   N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, American Mathematical Society, 2008, Chapter 2, nuclear maps and the completely positive approximation property (abelian C*-algebras are nuclear). Lean source: https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/main/BrownOzawa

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

theorem BrownOzawa.isNuclear_of_comm {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsNuclear A := by sorry
