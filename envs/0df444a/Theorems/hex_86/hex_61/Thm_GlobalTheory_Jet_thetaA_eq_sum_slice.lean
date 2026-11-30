-- Prove2me | Theorems.hex_86.hex_61.Thm_GlobalTheory_Jet_thetaA_eq_sum_slice
-- name    : GlobalTheory.Jet.thetaA_eq_sum_slice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:14:31.605555+00:00
-- url     : https://prove2.me/theorems/8661281b-5c25-5657-b55a-7afcbaefe126
-- title:
--   Jet: theta A eq sum slice
-- statement:
--   The Jet construction uses the theta A eq sum slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KHighestEqSmulOfMinusKilled.lean#L146-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/KHighestEqSmulOfMinusKilled.lean#L146-L172

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_d7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlices
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KHighestEqSmulOfMinusKilled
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
open GlobalTheory GlobalTheory.Jet

theorem GlobalTheory.Jet.thetaA_eq_sum_slice {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n j : ℕ}
    (E : Fin n → Fin n → Module.End ℂ V) (F : Arr V n (j + 1)) :
    thetaA E (j + 1) F = ∑ α' : Fin j → Fin n × Fin n, ew E (List.ofFn α').reverse
      (∑ a, ∑ b, E a b (at1 (sliceLin V n α' F) a b)) := by sorry
