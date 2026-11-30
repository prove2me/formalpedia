-- Prove2me | Theorems.hex_66.hex_89.Thm_GlobalTheory_ringHom_independent_via_algebraMap
-- name    : GlobalTheory.ringHom_independent_via_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:37:03.185262+00:00
-- url     : https://prove2.me/theorems/66892914-1a68-4ae8-b1b5-a646959f3dd2
-- title:
--   Global Theory: ring Hom independent via algebra Map
-- statement:
--   The Global Theory construction uses the ring Hom independent via algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomsLinearlyIndependent.lean#L7-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomsLinearlyIndependent.lean#L7-L25

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_f3.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsLinearlyIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.ringHom_independent_via_algebraMap :
    ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ],
      Function.Injective (algebraMap O C) → ∀ (S : Finset (Λ →+* O)) (c : (Λ →+* O) → C),
        (∀ a : Λ, ∑ σ ∈ S, c σ * algebraMap O C (σ a) = 0) → ∀ σ ∈ S, c σ = 0 := by sorry
