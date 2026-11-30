-- Prove2me | Theorems.hex_9d.hex_2a.Thm_GlobalTheory_SmoothConv_EntrySmoothAt_add
-- name    : GlobalTheory.SmoothConv.EntrySmoothAt.add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:20:40.389621+00:00
-- url     : https://prove2.me/theorems/9d2a13d8-9e60-5d96-9fde-ba3f03498960
-- title:
--   Entry Smooth At: add
-- statement:
--   The Entry Smooth At construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmoothContinuousConvolutionRealPointsUnitary.lean#L61-L62

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
variable {f g : P → Matrix (Fin n) (Fin n) ℂ} {x : P}

theorem GlobalTheory.SmoothConv.EntrySmoothAt.add (hf : EntrySmoothAt f x) (hg : EntrySmoothAt g x) :
    EntrySmoothAt (fun y => f y + g y) x := by sorry
