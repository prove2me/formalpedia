-- Prove2me | Theorems.hex_94.hex_8b.Thm_GlobalTheory_T_ring_homs_linearly_independent
-- name    : GlobalTheory.T.ring_homs_linearly_independent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:14.587033+00:00
-- url     : https://prove2.me/theorems/948b842d-ce2a-48de-97f5-5d35f46adb02
-- title:
--   T: ring homs linearly independent
-- statement:
--   The T construction uses the ring homs linearly independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomsLinearlyIndependentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomsLinearlyIndependentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f3.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsLinearlyIndependent
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_34.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsLinearlyIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ring_homs_linearly_independent : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ], Function.Injective (algebraMap O C) → ∀ (S : Finset (Λ →+* O)) (c : (Λ →+* O) → C), (∀ a : Λ, ∑ σ ∈ S, c σ * algebraMap O C (σ a) = 0) → ∀ σ ∈ S, c σ = 0 := by sorry
