-- Prove2me | Theorems.hex_6d.hex_19.Thm_GlobalTheory_T_etaleCohomologyEquivalence_baseChange_cechAugmentation
-- name    : GlobalTheory.T.etaleCohomologyEquivalence_baseChange_cechAugmentation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T17:25:42.606551+00:00
-- url     : https://prove2.me/theorems/6d19a402-348a-57a6-bd6e-c6b784fe74d1
-- title:
--   T: etale Cohomology Equivalence base Change cech Augmentation
-- statement:
--   The T construction uses the etale Cohomology Equivalence base Change cech Augmentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyEquivalenceBaseChangeCechAugmentaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyEquivalenceBaseChangeCechAugmentaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_02.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBaseChangeCechAugmenta
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBaseChangeCechAugmentaStatement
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

theorem GlobalTheory.T.etaleCohomologyEquivalence_baseChange_cechAugmentation : ∀ (R : Type) [CommRing R] (F : Shv R) (S W V : Scheme.{0}) (r : W ⟶ S) (f : V ⟶ W), Etale f → Surjective f → ∀ U : Over S, Eqv R ((bcMap (cechAug f) (sch.map r)).app U) F := by sorry
