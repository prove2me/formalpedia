-- Prove2me | Theorems.hex_a7.hex_64.Thm_GlobalTheory_HermEichler_hf_neg_right
-- name    : GlobalTheory.HermEichler.hf_neg_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:33.955483+00:00
-- url     : https://prove2.me/theorems/a764807b-e101-44ba-8aff-755390b8b4b4
-- title:
--   Herm Eichler: hf neg right
-- statement:
--   The Herm Eichler construction uses the hf neg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L52-L55

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.HermEichler.hf_neg_right (v w : Fin n → R) : hf c J v (-w) = -hf c J v w := by sorry
