-- Prove2me | Theorems.hex_be.hex_0a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_measurableEmbedding_symm_b9e56955a99f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_measurableEmbedding_symm_b9e56955a99f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:36:09.075397+00:00
-- url     : https://prove2.me/theorems/be0aeaeb-d937-5685-8f56-8aeb5307b266
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord measurable Embedding symm b9e56955a99f: P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord measurable Embedding symm b9e569
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord measurable Embedding symm b9e56955a99f construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fou Coord measurable Embedding symm b9e56955a99f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralSelfDualEqAdelicFourier.lean#L70-L71

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V]
  [BorelSpace V] [DecidableEq ι] (e : V ≃ₜ+ (ι → 𝔸[K]))

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_measurableEmbedding_symm_b9e56955a99f : MeasurableEmbedding e.symm := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«FouCoord».«measurableEmbedding_symm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_measurableEmbedding_symm_b9e56955a99f
