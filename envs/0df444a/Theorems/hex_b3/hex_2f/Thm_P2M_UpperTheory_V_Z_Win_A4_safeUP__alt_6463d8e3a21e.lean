-- Prove2me | Theorems.hex_b3.hex_2f.Thm_P2M_UpperTheory_V_Z_Win_A4_safeUP__alt_6463d8e3a21e
-- name    : P2M_UpperTheory_V_Z_Win_A4_safeUP__alt_6463d8e3a21e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T03:32:50.332683+00:00
-- url     : https://prove2.me/theorems/b32fcedc-8d78-54ff-a628-b042755b8bb5
-- title:
--   P2 M Upper Theory V Z Win A4 safe UP  alt 6463d8e3a21e: P2 M Upper Theory V Z Win A4 safe UP  alt 6463d8e3a21e
-- statement:
--   The P2 M Upper Theory V Z Win A4 safe UP  alt 6463d8e3a21e construction uses the P2 M Upper Theory V Z Win A4 safe UP  alt 6463d8e3a21e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/SafeUP.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/SafeUP.lean#L16-L19

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_20.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlAllOf
import Definitions.hex_77.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutomorphicFormHyp
import Definitions.hex_15.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_SafeUP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.A4

theorem P2M_UpperTheory_V_Z_Win_A4_safeUP__alt_6463d8e3a21e (_P : _root_.UpperTheory.V.Af.Hypotheses') {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {n M : ℕ}
    {m : Fin n → ℤ} {ι : Qbar l ≃+* ℂ} {r : G ℚ Ω →* GL (Fin n) (Qbar l)} (hi : IsIrr r) (hl : Level l M m r) (ha : IsAutQA ι r)
    (h : SafeRA l M m r) : SafePA l M m r := by sorry

alias «UpperTheory».«V».«Z».«Win».«A4».«safeUP'_alt» := P2M_UpperTheory_V_Z_Win_A4_safeUP__alt_6463d8e3a21e
