-- Prove2me | Theorems.hex_c9.hex_a1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_selfDual_std_00ee550713d4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_selfDual_std_00ee550713d4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:22.774729+00:00
-- url     : https://prove2.me/theorems/c9a1eb27-363c-5f10-9be4-054e7ab2664f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Sd Exist self Dual std 00ee550713d4: P2 M Global Theory Companion Theory Hypotheses  Sd Exist self Dual std 00ee550713d4
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Sd Exist self Dual std 00ee550713d4 construction uses the P2 M Global Theory Companion Theory Hypotheses  Sd Exist self Dual std 00ee550713d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L226-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L226-L238

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_54.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualAdelicMeasures
import Definitions.hex_91.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTwistBySymmetricAuto
import Definitions.hex_d8.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquiv
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
import Theorems.hex_5c.hex_ac.Thm_GlobalTheory_CompanionTheory_SW_SDOne_selfDual_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SdExist
open MeasureTheory Topology
open GroundTheory.Automorphic.GJMatrix GroundTheory.Global NumberField NumberField.mixedEmbedding
  IsDedekindDomain
open scoped SchwartzMap
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_selfDual_std_00ee550713d4 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.SelfDual (adeleMeasurePi K (ι := ι))
    (fun x y => ((adelicChar K (∑ i, x i * y i) : Circle) : ℂ)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«SdExist».«selfDual_std» := P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_selfDual_std_00ee550713d4
