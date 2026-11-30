-- Prove2me | Theorems.hex_bf.hex_af.Thm_GlobalTheory_HermEichler_hf_herm
-- name    : GlobalTheory.HermEichler.hf_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:55:24.123199+00:00
-- url     : https://prove2.me/theorems/bfaf64e1-bb1e-4eaf-87de-f5f3997c92fc
-- title:
--   Herm Eichler: hf herm
-- statement:
--   The Herm Eichler construction uses the hf herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L57-L62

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

theorem GlobalTheory.HermEichler.hf_herm (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) (v w : Fin n → R) :
    hf c J w v = c (hf c J v w) := by sorry
