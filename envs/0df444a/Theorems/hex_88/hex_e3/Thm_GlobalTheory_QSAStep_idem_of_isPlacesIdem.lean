-- Prove2me | Theorems.hex_88.hex_e3.Thm_GlobalTheory_QSAStep_idem_of_isPlacesIdem
-- name    : GlobalTheory.QSAStep.idem_of_isPlacesIdem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:26:18.77258+00:00
-- url     : https://prove2.me/theorems/88e3bf3f-bb63-5dd8-a0b9-0cdeeb1b2a73
-- title:
--   QSAStep: idem of is Places Idem
-- statement:
--   The QSAStep construction uses the idem of is Places Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneQuaternionNearConjRationalTimesSupported.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOneQuaternionNearConjRationalTimesSupported.lean#L17-L31

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_b8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveStrongApproximationAvoidingFinsetStatement
import Definitions.hex_36.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPureQuaternionSqOfAdelicStatement
import Definitions.hex_98.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitIntertwinerAdelicQuaternionStatement
import Definitions.hex_66.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenAdelesStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneQuaternionNearConjRationalTimesSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QSAStep

theorem GlobalTheory.QSAStep.idem_of_isPlacesIdem {F : Type} [Field F] [NumberField F] {S₁ : Finset (InfinitePlace F)}
    {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {ε : AF F} (h : IsPlacesIdem S₁ S₂ ε) : ε * ε = ε := by sorry
