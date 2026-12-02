-- Prove2me | Theorems.hex_a8.hex_06.Thm_GlobalTheory_T_etaleFaithfullyFlatRingHom_basic_properties
-- name    : GlobalTheory.T.etaleFaithfullyFlatRingHom_basic_properties
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:26:07.334363+00:00
-- url     : https://prove2.me/theorems/a80618a1-7797-5705-aaef-d3f9f16867ff
-- title:
--   T: etale Faithfully Flat Ring Hom basic properties
-- statement:
--   The T construction uses the etale Faithfully Flat Ring Hom basic properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleFaithfullyFlatRingHomBasicPropertiesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleFaithfullyFlatRingHomBasicPropertiesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_21.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicProperties
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_6c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicPropertiesStatement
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

theorem GlobalTheory.T.etaleFaithfullyFlatRingHom_basic_properties : (EtFF.IsMultiplicative ∧ EtFF.IsStableUnderCobaseChange ∧ EtFF.RespectsIso) ∧ (∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g ↔ Etale (Spec.map g) ∧ Surjective (Spec.map g)) ∧ ∀ (A B : CommRingCat.{0}) (g : A ⟶ B), EtFF g → Algebra.FiniteType ℤ A → Algebra.FiniteType ℤ B := by sorry
