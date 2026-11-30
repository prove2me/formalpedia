-- Prove2me | Theorems.hex_77.hex_ba.Thm_GlobalTheory_HermEichler_hf_single
-- name    : GlobalTheory.HermEichler.hf_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:38.797979+00:00
-- url     : https://prove2.me/theorems/77bad0bd-70e3-4344-b3b0-1722602b3f35
-- title:
--   Herm Eichler: hf single
-- statement:
--   The Herm Eichler construction uses the hf single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L70-L76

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

theorem GlobalTheory.HermEichler.hf_single (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    hf c M (Pi.single i 1) (Pi.single j 1) = M i j := by sorry
