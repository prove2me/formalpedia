-- Prove2me | Theorems.hex_92.hex_63.Thm_GlobalTheory_T_cohomologyContinuous_base_change_of_levels
-- name    : GlobalTheory.T.cohomologyContinuous_base_change_of_levels
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:43:52.172614+00:00
-- url     : https://prove2.me/theorems/926313bc-0081-5ba2-bbc7-9822488c483b
-- title:
--   T: cohomology Continuous base change of levels
-- statement:
--   The T construction uses the cohomology Continuous base change of levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousBaseChangeOfLevelsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologyContinuousBaseChangeOfLevelsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_63.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousBaseChangeOfLevels
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_16.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyContinuousBaseChangeOfLevelsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cohomologyContinuous_base_change_of_levels : ∀ (R : Type) [CommRing R] (F : Shv R) (S : Scheme.{0}) (E : Spc) (p : E ⟶ sch.obj S) (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G), (∀ k : SimplexCategoryᵒᵖ, ∃ (X : Scheme.{0}) (r : X ⟶ S) (e : yoneda.obj X ≅ E.obj k), e.hom ≫ p.app k = yoneda.map r ∧ ContCone R F ((bc (sch.map r)).mapCone c)) → ContCone R F ((bc p).mapCone c) := by sorry
