-- Prove2me | Theorems.hex_5a.hex_84.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_H
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.finite_H
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:48:21.365139+00:00
-- url     : https://prove2.me/theorems/5a840015-a956-556c-b718-005b919f8bf9
-- title:
--   Proj Space: finite H
-- statement:
--   The Proj Space construction uses the finite H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerreP.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/SerreP.lean#L95-L97

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Definitions.hex_3f.hex_43.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerreP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.finite_H (G : (projectiveSpace A n).Modules) (hG : IsCoherent G) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb G) p) := by sorry
