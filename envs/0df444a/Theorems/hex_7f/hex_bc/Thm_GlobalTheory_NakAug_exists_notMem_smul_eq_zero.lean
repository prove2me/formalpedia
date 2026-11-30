-- Prove2me | Theorems.hex_7f.hex_bc.Thm_GlobalTheory_NakAug_exists_notMem_smul_eq_zero
-- name    : GlobalTheory.NakAug.exists_notMem_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:54.517948+00:00
-- url     : https://prove2.me/theorems/7fbc60f3-a8db-4077-abd6-f678c0e7c556
-- title:
--   Nak Aug: exists not Mem smul eq zero
-- statement:
--   The Nak Aug construction uses the exists not Mem smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNotMemSmulEqZeroOfSubmodule.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNotMemSmulEqZeroOfSubmodule.lean#L20-L32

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

theorem GlobalTheory.NakAug.exists_notMem_smul_eq_zero {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] (P : Ideal A) [P.IsPrime] (t : A) (ht : t ∉ P)
    (h : ∀ m : M, t • m ∈ P • (⊤ : Submodule A M)) :
    ∃ g : A, g ∉ P ∧ ∀ m : M, g • m = 0 := by sorry
