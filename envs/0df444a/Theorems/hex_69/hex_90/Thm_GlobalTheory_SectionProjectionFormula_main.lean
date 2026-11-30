-- Prove2me | Theorems.hex_69.hex_90.Thm_GlobalTheory_SectionProjectionFormula_main
-- name    : GlobalTheory.SectionProjectionFormula.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:04:56.739448+00:00
-- url     : https://prove2.me/theorems/69905320-a6d4-4bfe-8c7e-1685085c8065
-- title:
--   Section Projection Formula: main
-- statement:
--   The Section Projection Formula construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L226-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousSec.lean#L226-L226

import Mathlib
import Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SectionProjectionFormula
variable {ι : Type} [Fintype ι] {A : Type} {B : ι → Type} {G : Type}
  [Group G] [Group A] [∀ i, Group (B i)]

theorem GlobalTheory.SectionProjectionFormula.main : ∀ {G A ι : Type} [inst : Fintype ι] {B : ι → Type} [inst_1 : Group G] [inst_2 : TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [inst_7 : MeasurableSpace G] [BorelSpace G] [inst_9 : Group A] [inst_10 : TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A] [inst_15 : MeasurableSpace A] [BorelSpace A] [inst_17 : (i : ι) → Group (B i)] [inst_18 : (i : ι) → TopologicalSpace (B i)] [∀ (i : ι), IsTopologicalGroup (B i)] [∀ (i : ι), LocallyCompactSpace (B i)] [∀ (i : ι), SecondCountableTopology (B i)] [∀ (i : ι), T2Space (B i)] [inst_23 : (i : ι) → MeasurableSpace (B i)] [∀ (i : ι), BorelSpace (B i)] (μ : MeasureTheory.Measure G) [MeasureTheory.Measure.IsHaarMeasure μ] (μA : MeasureTheory.Measure A) [MeasureTheory.Measure.IsHaarMeasure μA] (μB : (i : ι) → MeasureTheory.Measure (B i)) [∀ (i : ι), MeasureTheory.Measure.IsHaarMeasure (μB i)] (πA : G →* A), Continuous (⇑πA : G → A) → ∀ (πB : (i : ι) → G →* B i), (∀ (i : ι), Continuous (⇑(πB i) : G → B i)) → ∀ (jA : A → G), Continuous jA → ∀ (jB : (i : ι) → B i → G), (∀ (i : ι), Continuous (jB i)) → (∀ (a : A), (πA : G → A) (jA a) = a) → (∀ (i : ι) (b : B i), (πA : G → A) (jB i b) = (1 : A)) → (∀ (i : ι) (a : A), (πB i : G → B i) (jA a) = (1 : B i)) → (∀ (i : ι) (b : B i), (πB i : G → B i) (jB i b) = b) → (∀ (i i' : ι) (b : B i'), i' ≠ i → (πB i : G → B i) (jB i' b) = (1 : B i)) → ∀ (R : G → ℂ), (∀ (a : A) (x : G), R (jA a * x) = R x) → (∀ (i : ι) (b : B i) (x : G), R (jB i b * x) = R x) → ∃ (c : ℂ), ∀ (f : A → ℂ) (g : (i : ι) → B i → ℂ), ∫ (x : G), (f ((πA : G → A) x) * ∏ i : ι, g i ((πB i : G → B i) x)) * R x ∂μ = c * ((∫ (a : A), f a ∂μA) * ∏ i : ι, ∫ (b : B i), g i b ∂μB i) := by sorry
