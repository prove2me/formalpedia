-- Prove2me | Theorems.hex_b0.hex_b3.Thm_GlobalTheory_NakAug_exists_notMem_smul_eq_zero_of_submodule
-- name    : GlobalTheory.NakAug.exists_notMem_smul_eq_zero_of_submodule
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:48.678206+00:00
-- url     : https://prove2.me/theorems/b0b3686c-fae9-5fda-99e0-7c54b0c71f2e
-- title:
--   Nak Aug: exists not Mem smul eq zero of submodule
-- statement:
--   The Nak Aug construction uses the exists not Mem smul eq zero of submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNotMemSmulEqZeroOfSubmodule.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNotMemSmulEqZeroOfSubmodule.lean#L34-L47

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

theorem GlobalTheory.NakAug.exists_notMem_smul_eq_zero_of_submodule {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (P : Ideal A) [P.IsPrime] (N : Submodule A M) (hN : N.FG) (t : A) (ht : t ∉ P)
    (h : ∀ m ∈ N, t • m ∈ P • N) :
    ∃ g : A, g ∉ P ∧ ∀ m ∈ N, g • m = 0 := by sorry
