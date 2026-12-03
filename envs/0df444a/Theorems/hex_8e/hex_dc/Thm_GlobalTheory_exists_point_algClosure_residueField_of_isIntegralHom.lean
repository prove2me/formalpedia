-- Prove2me | Theorems.hex_8e.hex_dc.Thm_GlobalTheory_exists_point_algClosure_residueField_of_isIntegralHom
-- name    : GlobalTheory.exists_point_algClosure_residueField_of_isIntegralHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:46:27.553499+00:00
-- url     : https://prove2.me/theorems/8edc0411-b920-5ca4-880b-39694e40d07b
-- title:
--   Global Theory: exists point alg Closure residue Field of is Integral Hom
-- statement:
--   The Global Theory construction uses the exists point alg Closure residue Field of is Integral Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointAlgClosureResidueFieldOfIntegralSurje.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointAlgClosureResidueFieldOfIntegralSurje.lean#L31-L49

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_a2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointAlgClosureResidueFieldOfIntegralSurje
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.exists_point_algClosure_residueField_of_isIntegralHom :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of A)),
    IsIntegralHom g → Surjective g → ∃ s : Spec (CommRingCat.of (AlgebraicClosure (IsLocalRing.ResidueField A))) ⟶ Y,
    s ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A (AlgebraicClosure (IsLocalRing.ResidueField A)))) := by sorry
