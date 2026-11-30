-- Prove2me | Theorems.hex_70.hex_6b.Thm_GlobalTheory_AdelicU_IsRestrGroup_exists_const
-- name    : GlobalTheory.AdelicU.IsRestrGroup.exists_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:06:55.130923+00:00
-- url     : https://prove2.me/theorems/706b5db2-bf61-5a13-b825-53e80e03be04
-- title:
--   Is Restr Group: exists const
-- statement:
--   The Is Restr Group construction uses the exists const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUniqueIsProdMeasureFinAway.lean#L132-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUniqueIsProdMeasureFinAway.lean#L132-L186

import Mathlib
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {G ι κ : Type} {H : ι → Type} {P : κ → Type} [Group G] [∀ i, Group (H i)] [∀ k, Group (P k)]
  (p : ∀ i, G →* H i) (q : ∀ k, G →* P k) (K : ∀ k, Subgroup (P k))
variable [TopologicalSpace G] [∀ i, TopologicalSpace (H i)] [∀ k, TopologicalSpace (P k)]
variable [Fintype ι] [MeasurableSpace G] [∀ i, MeasurableSpace (H i)] [∀ k, MeasurableSpace (P k)]
variable {p q K} {μi : ∀ i, Measure (H i)} {μf : ∀ k, Measure (P k)} {μ : Measure G}
variable [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, BorelSpace (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, T2Space (H i)]
  [∀ k, IsTopologicalGroup (P k)] [∀ k, BorelSpace (P k)] [∀ k, LocallyCompactSpace (P k)]
  [∀ k, SecondCountableTopology (P k)] [∀ k, T2Space (P k)]
omit [LocallyCompactSpace G] [SecondCountableTopology G]

theorem GlobalTheory.AdelicU.IsRestrGroup.exists_const (D : IsRestrGroup p q K) (μi : ∀ i, Measure (H i)) (μf : ∀ k, Measure (P k))
    [∀ i, (μi i).IsHaarMeasure] [∀ k, (μf k).IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure] (S : Finset κ) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ A B, (∀ i, MeasurableSet (A i)) → (∀ k ∈ S, MeasurableSet (B k)) →
      ν (cyl p q K S A B) = c * ((∏ i, μi i (A i)) * ∏ k ∈ S, μf k (B k)) := by sorry
