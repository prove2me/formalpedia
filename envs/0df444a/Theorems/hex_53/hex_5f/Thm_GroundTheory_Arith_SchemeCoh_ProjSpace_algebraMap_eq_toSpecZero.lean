-- Prove2me | Theorems.hex_53.hex_5f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_algebraMap_eq_toSpecZero
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.algebraMap_eq_toSpecZero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:10.614147+00:00
-- url     : https://prove2.me/theorems/535faaec-90f9-5e38-94bf-19e514560352
-- title:
--   Proj Space: algebra Map eq to Spec Zero
-- statement:
--   The Proj Space construction uses the algebra Map eq to Spec Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/PSpaceFinite.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/PSpaceFinite.lean#L72-L78

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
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
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] algebraOfOver

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.algebraMap_eq_toSpecZero (a : A) : algebraMap A Γ(projectiveSpace A n, ⊤) a =
    (Proj.toSpecZero (grading A n)).appTop
      ((Scheme.ΓSpecIso _).inv (algebraMap A (grading A n 0) a)) := by sorry
