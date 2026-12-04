-- Prove2me | Theorems.hex_d9.hex_59.Thm_GlobalTheory_T_etaleCechAugmentation_sepClosure_isEquivalence
-- name    : GlobalTheory.T.etaleCechAugmentation_sepClosure_isEquivalence
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:26.006054+00:00
-- url     : https://prove2.me/theorems/d9598168-ae91-575a-9fa6-45ba4954eb08
-- title:
--   T: etale Cech Augmentation sep Closure is Equivalence
-- statement:
--   The T construction uses the etale Cech Augmentation sep Closure is Equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechAugmentationSepClosureIsEquivalenceStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCechAugmentationSepClosureIsEquivalenceStatement.lean#L7-L11

import Mathlib
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationSepClosureIsEquivalence
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_cb.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationSepClosureIsEquivalenceStatement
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

theorem GlobalTheory.T.etaleCechAugmentation_sepClosure_isEquivalence : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω], Eqv R (cechAug (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) F := by sorry
