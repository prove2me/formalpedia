-- Prove2me | Theorems.hex_d6.hex_25.Thm_GlobalTheory_Jet_slice_sliceIns
-- name    : GlobalTheory.Jet.slice_sliceIns
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:47:40.040609+00:00
-- url     : https://prove2.me/theorems/d62562d3-eb39-51fe-8bbd-8f4c82551d24
-- title:
--   Jet: slice slice Ins
-- statement:
--   The Jet construction uses the slice slice Ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SymmetricKMapEqZeroOfVminusSlices.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SymmetricKMapEqZeroOfVminusSlices.lean#L23-L34

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_d7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlices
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
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n j : ℕ}

theorem GlobalTheory.Jet.slice_sliceIns (α' β' : Fin j → Fin n × Fin n) (m : Arr V n 1) :
    sliceLin V n β' (sliceIns α' m) = if β' = α' then m else 0 := by sorry
