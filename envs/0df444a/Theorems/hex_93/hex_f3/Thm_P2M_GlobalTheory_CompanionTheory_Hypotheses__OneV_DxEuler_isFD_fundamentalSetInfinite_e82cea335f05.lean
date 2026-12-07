-- Prove2me | Theorems.hex_93.hex_f3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_isFD_fundamentalSetInfinite_e82cea335f05
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_isFD_fundamentalSetInfinite_e82cea335f05
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:55.781129+00:00
-- url     : https://prove2.me/theorems/93f378b8-513a-5b0b-b357-9dcfe3aa515d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler is FD fundamental Set Infinite e82cea335f05: P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler is FD fundamental Set Infinit
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler is FD fundamental Set Infinite e82cea335f05 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler is FD fundamental Set Infinite e82cea335f05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsLocalApproximateIdentity.lean#L161-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsLocalApproximateIdentity.lean#L161-L182

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SelfDualTransport
import Definitions.hex_82.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasures
import Definitions.hex_2a.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphRankOneTuples
import Definitions.hex_51.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsFiniteAdeleHaarNormalized
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB
open scoped TensorProduct ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.DxEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GroundTheory.Global
attribute [local instance 100000] GroundTheory.Global.measurableSpace_adeleRing GroundTheory.Global.measurableSpace_infiniteAdeleRing

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_isFD_fundamentalSetInfinite_e82cea335f05 (ν : Measure (InfiniteAdeleRing F)) :
    IsAddFundamentalDomain (intInf F) (fundamentalSetInfinite F) ν := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«DxEuler».«isFD_fundamentalSetInfinite» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_isFD_fundamentalSetInfinite_e82cea335f05
