-- Prove2me | Theorems.hex_86.hex_6e.Thm_GlobalTheory_exists_global_of_isCoveringMap_etale
-- name    : GlobalTheory.exists_global_of_isCoveringMap_etale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:47.129143+00:00
-- url     : https://prove2.me/theorems/866e4745-165d-4313-b491-b084b2414490
-- title:
--   Global Theory: exists global of is Covering Map etale
-- statement:
--   The Global Theory construction uses the exists global of is Covering Map etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLiftGlobalPrimitive.lean#L7-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleLiftGlobalPrimitive.lean#L7-L42

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLiftGlobalPrimitive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PrimLift
open GlobalTheory

theorem GlobalTheory.exists_global_of_isCoveringMap_etale :
    ∀ {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : Set X → (X → ℂ) → Prop),
    (∀ O f, P O f → IsOpen O) →
    (∀ O O' f, P O f → IsOpen O' → O' ⊆ O → P O' f) →
    (∀ O f (c : ℂ), P O f → P O (fun y => f y + c)) →
    (∀ x, ∃ O f, x ∈ O ∧ P O f) →
    IsCoveringMap (GlobalTheory.PrimLift.Etale.proj P) →
    ∃ F : X → ℂ, ∀ x, ∃ O f, x ∈ O ∧ P O f ∧ Set.EqOn F f O := by sorry
