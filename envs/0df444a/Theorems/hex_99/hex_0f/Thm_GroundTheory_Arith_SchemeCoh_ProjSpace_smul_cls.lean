-- Prove2me | Theorems.hex_99.hex_0f.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_smul_cls
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.smul_cls
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:19:17.775825+00:00
-- url     : https://prove2.me/theorems/990fa493-5d43-5aec-a96a-02b0bd9a787b
-- title:
--   Proj Space: smul cls
-- statement:
--   The Proj Space construction uses the smul cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/PSpaceFinite.lean#L165-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/PSpaceFinite.lean#L165-L170

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Arith_SchemeCoh_push_d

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

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.smul_cls {k : ℤ} {p : ℕ} (a : A) (σ : Cochain (twistAb A n k) (cover A n) p)
    (hσ : d _ _ p σ = 0) :
    a • cls σ hσ = cls (push (cover A n) (smulAbRingHom (twistingSheaf (grading A n) k)
      (algebraMap A Γ(projectiveSpace A n, ⊤) a)).hom p σ)
        (by rw [← push_d, hσ, map_zero]) := by sorry
