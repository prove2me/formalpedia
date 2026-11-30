-- Prove2me | Theorems.hex_72.hex_55.Thm_GlobalTheory_mulEquivHaarChar_heisenberg_chart
-- name    : GlobalTheory.mulEquivHaarChar_heisenberg_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:07.740877+00:00
-- url     : https://prove2.me/theorems/7255f79b-b6b6-4afb-9fd9-34db568e125f
-- title:
--   Global Theory: mul Equiv Haar Char heisenberg chart
-- statement:
--   The Global Theory construction uses the mul Equiv Haar Char heisenberg chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureProductGroups.lean#L7-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureProductGroups.lean#L7-L82

import Mathlib
import Definitions.hex_c6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureProductGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory

theorem GlobalTheory.mulEquivHaarChar_heisenberg_chart (N A B : Type) [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [LocallyCompactSpace N]
    [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [LocallyCompactSpace B]
    [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    (Ψ : A × B ≃ₜ N) (ω : A → A → B) (hω : Continuous (fun p : A × A => ω p.1 p.2))
    (hlaw : ∀ a b a' b', Ψ (a, b) * Ψ (a', b') = Ψ (a + a', b + b' + ω a a'))
    (φ : N ≃ₜ* N) (L₁ : A ≃ₜ+ A) (L₂ : B ≃ₜ+ B) (hφ : ∀ a b, φ (Ψ (a, b)) = Ψ (L₁ a, L₂ b)) :
    mulEquivHaarChar φ = addEquivAddHaarChar L₁ * addEquivAddHaarChar L₂ := by sorry
