-- Prove2me | Theorems.hex_a8.hex_52.Thm_PositivityTheory_ThKEst_FiniteAdelicSupportCompactness_isCompact_intV
-- name    : PositivityTheory.ThKEst.FiniteAdelicSupportCompactness.isCompact_intV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:06:05.204652+00:00
-- url     : https://prove2.me/theorems/a852bf43-9ebc-565c-9582-ec1cee40948d
-- title:
--   Finite Adelic Support Compactness: is Compact int V
-- statement:
--   The Finite Adelic Support Compactness construction uses the is Compact int V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IsCompactIntV.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/IsCompactIntV.lean#L37-L41

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_e3.hex_65.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IsCompactIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.FiniteAdelicSupportCompactness
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKEst.FiniteAdelicSupportCompactness.isCompact_intV (u : HeightOneSpectrum (𝓞 F)) :
    IsCompact {x : κ → Fv F u | ∀ i, x i ∈ u.adicCompletionIntegers F} := by sorry
