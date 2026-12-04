-- Prove2me | Theorems.hex_4a.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_eq_fromOfGlobalSections_of_preimage_eq_top
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.eq_fromOfGlobalSections_of_preimage_eq_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:23:58.918688+00:00
-- url     : https://prove2.me/theorems/4a6b7739-404e-457c-8058-f4d025279d62
-- title:
--   Proj Space: eq from Of Global Sections of preimage eq top
-- statement:
--   The Proj Space construction uses the eq from Of Global Sections of preimage eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean#L168-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean#L168-L196

import Mathlib
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial
variable {A : Type u} [CommRing A] {n : ℕ}

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.eq_fromOfGlobalSections_of_preimage_eq_top {O : Scheme.{u}} (q : O ⟶ projectiveSpace A n)
    (k : Fin (n + 1)) (hq : q ⁻¹ᵁ Proj.basicOpen (grading A n) (X k) = ⊤) :
    q = Proj.fromOfGlobalSections (grading A n) ((q.appLE _ ⊤ hq.ge).hom.comp (chartHom k))
      (map_irrelevant_eq_top _ k (by
        rw [RingHom.comp_apply, chartHom_X_self, map_one]
        exact isUnit_one)) := by sorry
