-- Prove2me | Theorems.hex_9b.hex_92.Thm_GlobalTheory_Dec_exists_measurable_cutoff_fibre_integral_one
-- name    : GlobalTheory.Dec.exists_measurable_cutoff_fibre_integral_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:28:19.69282+00:00
-- url     : https://prove2.me/theorems/9b92a65c-23a1-55cd-a185-4dcd37e358c1
-- title:
--   Dec: exists measurable cutoff fibre integral one
-- statement:
--   The Dec construction uses the exists measurable cutoff fibre integral one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableCutoffFibreIntegralOneSubgroup.lean#L11-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableCutoffFibreIntegralOneSubgroup.lean#L11-L156

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_86.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCutoffFibreIntegralOneSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.exists_measurable_cutoff_fibre_integral_one (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (N : Subgroup G) (ν : Measure G)
    (_hN : IsClosed (N : Set G)) (hν : IsHaarSub (N : Set G) ν) :
    ∃ β : G → ENNReal, Measurable β ∧ (∀ y, β y ≠ ⊤) ∧ ∀ y, ∫⁻ m, β (m⁻¹ * y) ∂ν = 1 := by sorry
