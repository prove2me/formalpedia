-- Prove2me | Theorems.hex_80.hex_45.Thm_GlobalTheory_residueField_isSeparable_of_kummer_root
-- name    : GlobalTheory.residueField_isSeparable_of_kummer_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:19:35.04236+00:00
-- url     : https://prove2.me/theorems/804572f5-e717-4011-9295-0d55480610ab
-- title:
--   Global Theory: residue Field is Separable of kummer root
-- statement:
--   The Global Theory construction uses the residue Field is Separable of kummer root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarResidueFieldIsSeparable.lean#L16-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbhyankarResidueFieldIsSeparable.lean#L16-L50

import Mathlib
import Definitions.hex_a2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapIntegralClosureTensorEq
import Definitions.hex_72.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerEqPowRamificationIdxMulUnitIntegralClStatement
import Definitions.hex_f7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrExistsUnitPowEqMulUniformizerStatement
import Definitions.hex_5e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAevalValuationDvrStatement
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerResidueMemAdjoinUnitStatement
import Definitions.hex_14.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationNormalizationRootAdjoinIsDVRStatement
import Definitions.hex_88.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureTensorLocalizationInjectiveStatement
import Definitions.hex_ec.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationMulEqAevalRootStatement
import Definitions.hex_e5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarResidueFieldIsSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory

theorem GlobalTheory.residueField_isSeparable_of_kummer_root (T V : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra T V] [IsLocalHom (algebraMap T V)]
    (hinj : Function.Injective (algebraMap T V))
    (α : V) (ϖ u : T) (m k : ℕ) (hϖ : Irreducible ϖ) (hu : IsUnit u) (hk : IsUnit (k : T)) (hk0 : 0 < k) (hm0 : 0 < m)
    (hα : α ^ (m * k) = algebraMap T V (u * ϖ ^ k))
    (hgen : ∀ v : V, ∃ f g : Polynomial T, Polynomial.aeval α g ≠ 0 ∧ Polynomial.aeval α g * v = Polynomial.aeval α f) :
    Algebra.IsSeparable (IsLocalRing.ResidueField T) (IsLocalRing.ResidueField V) := by sorry
