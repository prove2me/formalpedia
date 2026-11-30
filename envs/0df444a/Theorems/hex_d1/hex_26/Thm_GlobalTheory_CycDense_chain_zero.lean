-- Prove2me | Theorems.hex_d1.hex_26.Thm_GlobalTheory_CycDense_chain_zero
-- name    : GlobalTheory.CycDense.chain_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:41:55.731934+00:00
-- url     : https://prove2.me/theorems/d12680ca-07a5-55f1-8e6b-e0272bb3924d
-- title:
--   Cyc Dense: chain zero
-- statement:
--   The Cyc Dense construction uses the chain zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ChainBound.lean#L55-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ChainBound.lean#L55-L70

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_39.hex_75.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuadraticInequalityBoundHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ChainBound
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
open GlobalTheory GlobalTheory.CycDense

theorem GlobalTheory.CycDense.chain_zero (f : ℕ → ℝ → ℂ) (C B D t : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hlt : C * t * Real.exp 1 < 1)
    (hd : ∀ m t, HasDerivAt (f m) (f (m + 1) t) t) (h0 : ∀ m, f m 0 = 0)
    (hM : ∀ m t, ‖f m t‖ ≤ D * (C ^ m * (B + m) ^ m)) : f 0 t = 0 := by sorry
