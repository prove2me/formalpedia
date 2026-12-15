-- Prove2me | Theorems.hex_85.hex_c7.Thm_BrownOzawa_IsNuclearMap_of_approx
-- name    : BrownOzawa.IsNuclearMap.of_approx
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:56:59.006426+00:00
-- url     : https://prove2.me/theorems/85c727d5-bef2-578a-aa0c-a609430d6752
-- title:
--   Point-norm limits of nuclear maps are nuclear
-- statement:
--   Let $A,B$ be C$^*$-algebras and $\theta\colon A\to B$ a map. Suppose that for every finite $F\subseteq A$ and $\varepsilon>0$ there is a nuclear map $\theta'\colon A\to B$ with
--   $$\|\theta'(a)-\theta(a)\|<\varepsilon\qquad(a\in F).$$
--   Then $\theta$ is nuclear. In other words, the nuclear maps are closed in the point-norm topology.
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

theorem BrownOzawa.IsNuclearMap.of_approx {θ : A → B}
    (h : ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ θ' : A → B, IsNuclearMap θ' ∧ ∀ a ∈ F, ‖θ' a - θ a‖ < ε) :
    IsNuclearMap θ := by sorry
