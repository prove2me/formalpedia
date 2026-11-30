-- Prove2me | Theorems.hex_8d.hex_5c.Thm_GlobalTheory_Jet_Anal_analytic_chain
-- name    : GlobalTheory.Jet.Anal.analytic_chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:11:19.93524+00:00
-- url     : https://prove2.me/theorems/8d5c482c-f8e7-5842-ba7a-eef83fb0163d
-- title:
--   Anal: analytic chain
-- statement:
--   The Anal construction uses the analytic chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestKTypeAnalytic.lean#L97-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestKTypeAnalytic.lean#L97-L153

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Definitions.hex_63.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotCdomAdd
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_73.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Anal

theorem GlobalTheory.Jet.Anal.analytic_chain {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (f : ℕ → ℝ → H)
    (M : ℕ → ℝ) (hd : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t) (hM : ∀ k t, ‖f k t‖ ≤ M k) (r : ℝ) (hr : 0 < r)
    (hs : Summable fun k : ℕ => r ^ k * M k / (k.factorial : ℝ)) : AnalyticOnNhd ℝ (f 0) Set.univ := by sorry
