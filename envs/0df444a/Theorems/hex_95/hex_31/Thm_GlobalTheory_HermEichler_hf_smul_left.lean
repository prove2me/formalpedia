-- Prove2me | Theorems.hex_95.hex_31.Thm_GlobalTheory_HermEichler_hf_smul_left
-- name    : GlobalTheory.HermEichler.hf_smul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:55:26.595367+00:00
-- url     : https://prove2.me/theorems/953138cf-25e5-42db-aec4-3a4a74c4e305
-- title:
--   Herm Eichler: hf smul left
-- statement:
--   The Herm Eichler construction uses the hf smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L28-L29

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

theorem GlobalTheory.HermEichler.hf_smul_left (a : R) (v w : Fin n → R) : hf c J (a • v) w = a * hf c J v w := by sorry
