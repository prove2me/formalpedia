-- Prove2me | Theorems.hex_81.hex_59.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_exists_test_3ff3c159deda
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_exists_test_3ff3c159deda
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:55:30.427037+00:00
-- url     : https://prove2.me/theorems/81592857-07a6-5ba4-a626-cb1f0e858cea
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord exists test 3ff3c159deda: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord exists test 3ff3c159deda
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord exists test 3ff3c159deda construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord exists test 3ff3c159deda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L21-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L21-L61

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_exists_test_3ff3c159deda (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] :
    ∃ f ∈ schwartzBruhatPi K ι, HasCompactSupport f ∧ f 0 = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«exists_test» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_exists_test_3ff3c159deda
