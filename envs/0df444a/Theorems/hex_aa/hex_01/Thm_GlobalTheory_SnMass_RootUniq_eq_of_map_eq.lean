-- Prove2me | Theorems.hex_aa.hex_01.Thm_GlobalTheory_SnMass_RootUniq_eq_of_map_eq
-- name    : GlobalTheory.SnMass.RootUniq.eq_of_map_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:01:39.012719+00:00
-- url     : https://prove2.me/theorems/aa0135d4-e733-5372-b360-87a17ed7b339
-- title:
--   Root Uniq: eq of map eq
-- statement:
--   The Root Uniq construction uses the eq of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L227-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L227-L236

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq

theorem GlobalTheory.SnMass.RootUniq.eq_of_map_eq {α β : Type} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [BorelSpace β] {S : Set α} (hS : MeasurableSet S)
    {f : α → β} (hf : Continuous f) (hi : Set.InjOn f S) {μ ν : Measure α} (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0)
    (h : μ.map f = ν.map f) : μ = ν := by sorry
