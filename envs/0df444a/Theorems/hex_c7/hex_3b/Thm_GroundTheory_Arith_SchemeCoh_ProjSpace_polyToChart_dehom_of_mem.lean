-- Prove2me | Theorems.hex_c7.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_polyToChart_dehom_of_mem
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.polyToChart_dehom_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:09:49.971808+00:00
-- url     : https://prove2.me/theorems/c73b1f3d-8e28-5524-bdd5-5a6a53c564dc
-- title:
--   Proj Space: poly To Chart dehom of mem
-- statement:
--   The Proj Space construction uses the poly To Chart dehom of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjSpaceHom.lean#L70-L78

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

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.polyToChart_dehom_of_mem (i : Fin (n + 1)) {m : ℕ} {a : MvPolynomial (Fin (n + 1)) A}
    (ha : a ∈ grading A n m) :
    polyToChart A i (dehom A i a) =
      Away.mk (grading A n) (X_mem i) m a (by rwa [smul_eq_mul, mul_one]) := by sorry
