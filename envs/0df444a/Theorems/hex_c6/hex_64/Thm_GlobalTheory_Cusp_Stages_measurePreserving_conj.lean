-- Prove2me | Theorems.hex_c6.hex_64.Thm_GlobalTheory_Cusp_Stages_measurePreserving_conj
-- name    : GlobalTheory.Cusp.Stages.measurePreserving_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:24:34.711258+00:00
-- url     : https://prove2.me/theorems/c66471a6-3694-591f-adb2-9dbc5a6714bf
-- title:
--   Stages: measure Preserving conj
-- statement:
--   The Stages construction uses the measure Preserving conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L81-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L81-L106

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Stages
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ N N' : Subgroup G} [DiscreteTopology Γ] [LocallyCompactSpace N]
  [LocallyCompactSpace N']

theorem GlobalTheory.Cusp.Stages.measurePreserving_conj (hc : Cocompact Γ N) (μ : Measure N) [μ.IsHaarMeasure] {γ : G} (hγ : γ ∈ Γ)
    (h1 : ∀ n ∈ N, γ * n * γ⁻¹ ∈ N) (h2 : ∀ n ∈ N, γ⁻¹ * n * γ⁻¹⁻¹ ∈ N) :
    MeasurePreserving (fun n : N => (⟨γ * n * γ⁻¹, h1 _ n.2⟩ : N)) μ μ := by sorry
