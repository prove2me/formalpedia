-- Prove2me | Theorems.hex_5c.hex_c1.Thm_UpperTheory_exists_schwartz_character_average
-- name    : UpperTheory.exists_schwartz_character_average
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:35.430883+00:00
-- url     : https://prove2.me/theorems/5cc161d4-05d6-5a3f-b204-efcf3aaf4819
-- title:
--   Upper Theory: exists schwartz character average
-- statement:
--   The Upper Theory construction uses the exists schwartz character average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSchwartzCharacterAverage.lean#L10-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSchwartzCharacterAverage.lean#L10-L79

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_34.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSchwartzCharacterAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny

theorem UpperTheory.exists_schwartz_character_average :
    ∀ (Y N : Type) [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [AddCommGroup N] [Module ℂ N]
        (S : Submodule ℂ N) (L L' : AddSubgroup Y), IsCompact (L : Set Y) → IsOpen (L' : Set Y) →
        ∀ (p : Y → N) (φ₀ : N), (∀ y, p y ∈ S) → (∀ y ∈ L', p y = φ₀) →
        ∀ ξ : Y → ℂ, (∀ x y, ξ (x + y) = ξ x * ξ y) → (∀ y ∈ L', ξ y = 1) →
        ∃ φ ∈ S, ∀ (J : N → ℂ) (η : Y → ℂ), (∀ x ∈ S, ∀ y ∈ S, J (x + y) = J x + J y) → (∀ (c : ℂ), ∀ x ∈ S, J (c • x) = c * J x) →
          (∀ x y, η (x + y) = η x * η y) → (∀ y, J (p y) = η y * J φ₀) →
          ((∀ y ∈ L, ξ y * η y = 1) → J φ = J φ₀) ∧ (¬ (∀ y ∈ L, ξ y * η y = 1) → J φ = 0) := by sorry
