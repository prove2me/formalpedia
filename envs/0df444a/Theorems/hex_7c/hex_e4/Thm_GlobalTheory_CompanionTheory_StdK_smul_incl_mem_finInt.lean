-- Prove2me | Theorems.hex_7c.hex_e4.Thm_GlobalTheory_CompanionTheory_StdK_smul_incl_mem_finInt
-- name    : GlobalTheory.CompanionTheory.StdK.smul_incl_mem_finInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:39.31935+00:00
-- url     : https://prove2.me/theorems/7ce4a83f-9ea8-568d-91c6-7208e6d22d56
-- title:
--   Std K: smul incl mem fin Int
-- statement:
--   The Std K construction uses the smul incl mem fin Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactStandardMaximal.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactStandardMaximal.lean#L56-L61

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryOneParameterRealPlaceComponent
import Definitions.hex_7a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdK
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.StdK.smul_incl_mem_finInt {a : AF F} (ha : ∀ v, evFin F v a ∈ v.adicCompletionIntegers F) (o : 𝓞 E) :
    a • inclR (F := F) (E := E) (AF F) (o : E) ∈ finInt F E := by sorry
