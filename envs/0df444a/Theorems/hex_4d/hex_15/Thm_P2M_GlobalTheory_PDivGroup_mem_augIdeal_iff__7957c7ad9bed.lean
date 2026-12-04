-- Prove2me | Theorems.hex_4d.hex_15.Thm_P2M_GlobalTheory_PDivGroup_mem_augIdeal_iff__7957c7ad9bed
-- name    : P2M_GlobalTheory_PDivGroup_mem_augIdeal_iff__7957c7ad9bed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:26:39.515074+00:00
-- url     : https://prove2.me/theorems/4d15da56-8370-51eb-acae-e877637ec4a2
-- title:
--   P2 M Global Theory PDiv Group mem aug Ideal iff  7957c7ad9bed: P2 M Global Theory PDiv Group mem aug Ideal iff  7957c7ad9bed
-- statement:
--   The P2 M Global Theory PDiv Group mem aug Ideal iff  7957c7ad9bed construction uses the P2 M Global Theory PDiv Group mem aug Ideal iff  7957c7ad9bed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomEqZeroOfIsConnOfIsEt.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomEqZeroOfIsConnOfIsEt.lean#L19-L21

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_29.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFinite
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} {k : Type} [Field k]
omit [Field k]

theorem P2M_GlobalTheory_PDivGroup_mem_augIdeal_iff__7957c7ad9bed {R A : Type} [CommRing R] [CommRing A] [Bialgebra R A] (a : A) :
    a ∈ augIdeal R A ↔ counit (R := R) a = 0 := by sorry

alias «GlobalTheory».«PDivGroup».«mem_augIdeal_iff'» := P2M_GlobalTheory_PDivGroup_mem_augIdeal_iff__7957c7ad9bed
