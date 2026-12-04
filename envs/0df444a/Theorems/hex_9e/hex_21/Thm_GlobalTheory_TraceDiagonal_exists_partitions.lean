-- Prove2me | Theorems.hex_9e.hex_21.Thm_GlobalTheory_TraceDiagonal_exists_partitions
-- name    : GlobalTheory.TraceDiagonal.exists_partitions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:26:09.80901+00:00
-- url     : https://prove2.me/theorems/9e2184a6-56ad-54dd-a1af-c43ee2cf9c2c
-- title:
--   Trace Diagonal: exists partitions
-- statement:
--   The Trace Diagonal construction uses the exists partitions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L292-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean#L292-L346

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ContinuousLinearMap Filter GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
open scoped InnerProductSpace Topology ComplexConjugate
open GlobalTheory GlobalTheory.TraceDiagonal
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable [IsFiniteMeasure ν]
variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : X → Y}
variable [SecondCountableTopology Y]

theorem GlobalTheory.TraceDiagonal.exists_partitions (hs : Measurable s) {Ω : Set Y} (hΩ : IsCompact Ω) {E : Set X} (hE : MeasurableSet E)
    (hEΩ : E ⊆ s ⁻¹' Ω) :
    ∃ (n : ℕ → ℕ) (A : ∀ m, Fin (n m) → Set X), (∀ m i, MeasurableSet (A m i)) ∧
      (∀ m, Pairwise (Function.onFun Disjoint (A m))) ∧ ∀ k : Y × Y → ℂ, Continuous k →
        Tendsto (fun m => ∑ i, (ν.real (A m i) : ℂ)⁻¹ * ∫ x in A m i, ∫ y in A m i, k (s x, s y) ∂ν ∂ν) atTop
          (𝓝 (∫ x in E, k (s x, s x) ∂ν)) := by sorry
