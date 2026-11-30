-- Prove2me | Theorems.hex_6f.hex_01.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_chart_identity
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.chart_identity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:12:46.708044+00:00
-- url     : https://prove2.me/theorems/6f01bb61-7ada-5710-b222-5da2a9643198
-- title:
--   Proj Space: chart identity
-- statement:
--   The Proj Space construction uses the chart identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean#L113-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean#L113-L147

import Mathlib
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
import Definitions.hex_74.hex_0e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveSpaceChart
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem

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

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.chart_identity (j k : Fin (n + 1)) {t : ℕ} {a : MvPolynomial (Fin (n + 1)) A}
    (ha : a ∈ grading A n (t • 1)) :
    (projectiveSpace A n).presheaf.map (homOfLE (basicOpen_mul_le_right j k)).op
        (Proj.awayToSection (grading A n) (X j) (Away.mk (grading A n) (X_mem j) t a ha)) *
      (projectiveSpace A n).presheaf.map (homOfLE (basicOpen_mul_le_left j k)).op
        (chartHom k (X j)) ^ t =
    (projectiveSpace A n).presheaf.map (homOfLE (basicOpen_mul_le_left j k)).op (chartHom k a) := by sorry
