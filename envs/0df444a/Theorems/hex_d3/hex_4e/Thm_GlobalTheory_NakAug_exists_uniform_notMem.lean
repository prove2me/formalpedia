-- Prove2me | Theorems.hex_d3.hex_4e.Thm_GlobalTheory_NakAug_exists_uniform_notMem
-- name    : GlobalTheory.NakAug.exists_uniform_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:54.99216+00:00
-- url     : https://prove2.me/theorems/d34e2a87-6e52-5b5b-8b80-1be94e264bef
-- title:
--   Nak Aug: exists uniform not Mem
-- statement:
--   The Nak Aug construction uses the exists uniform not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNotMemSmulEqZeroOfSubmodule.lean#L49-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNotMemSmulEqZeroOfSubmodule.lean#L49-L73

import Mathlib
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Polynomial
open GlobalTheory GlobalTheory.NakAug

theorem GlobalTheory.NakAug.exists_uniform_notMem {A M M' : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] [Module.Finite A M] (P : Ideal A) [hP : P.IsPrime]
    (S : Submodule A M') (D : M →ₗ[A] M') (h : ∀ b, ∃ f : A, f ∉ P ∧ f • D b ∈ S) :
    ∃ f : A, f ∉ P ∧ ∀ b, f • D b ∈ S := by sorry
