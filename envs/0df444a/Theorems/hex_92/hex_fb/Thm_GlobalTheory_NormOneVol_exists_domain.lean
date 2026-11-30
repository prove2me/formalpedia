-- Prove2me | Theorems.hex_92.hex_fb.Thm_GlobalTheory_NormOneVol_exists_domain
-- name    : GlobalTheory.NormOneVol.exists_domain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:01:48.312355+00:00
-- url     : https://prove2.me/theorems/92fbe638-7c2d-5055-b5ab-798f58306a22
-- title:
--   Norm One Vol: exists domain
-- statement:
--   The Norm One Vol construction uses the exists domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L7-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlNormOneAdelicQuotientVolumeOneEqResidue.lean#L7-L71

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol

theorem GlobalTheory.NormOneVol.exists_domain {Γ X : Type} [Group Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) (act : Γ → X → X) (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (hm : ∀ g, Measurable (act g))
    (hμ : ∀ g s, MeasurableSet s → μ (act g ⁻¹' s) = μ s)
    (T : Subgroup Γ) [Finite T] (C A : Set X) (hC : MeasurableSet C) (hA : MeasurableSet A)
    (hinv : ∀ g, ∀ x ∈ A, act g x ∈ A) (hcov : ∀ x ∈ A, ∃ g, act g x ∈ C)
    (hT : ∀ x ∈ C, ∀ g, act g x ∈ C ↔ g ∈ T) (hfree : ∀ x ∈ C, ∀ g, act g x = x → g = 1) :
    ∃ F : Set X, MeasurableSet F ∧ (∀ x ∈ A, ∃ g, act g x ∈ F) ∧
      (Nat.card T : ENNReal) * μ F = μ (C ∩ A) ∧
      ∀ D : Set X, MeasurableSet D → (∀ x ∈ A, ∃ g, act g x ∈ D) → μ F ≤ μ D := by sorry
