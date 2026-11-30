-- Prove2me | Theorems.hex_9a.hex_75.Thm_GlobalTheory_HermEichler_eich_map
-- name    : GlobalTheory.HermEichler.eich_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:59:22.460884+00:00
-- url     : https://prove2.me/theorems/9a75cee5-963d-4d25-83fe-5a45351a5f78
-- title:
--   Herm Eichler: eich map
-- statement:
--   The Herm Eichler construction uses the eich map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L164-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L164-L170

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
variable {R : Type} [CommRing R] {c : R →+* R} {n m : ℕ} {J : Matrix (Fin n) (Fin n) R}

theorem GlobalTheory.HermEichler.eich_map {S : Type} [CommRing S] (f : R →+* S) (c' : S →+* S) (hf' : ∀ r, f (c r) = c' (f r))
    (x : Fin n → R) (ι : Matrix (Fin n) (Fin m) R) (a : R) (v : Fin m → R) :
    (eich c J x ι a v).map f = eich c' (J.map f) (fun i => f (x i)) (ι.map f) (f a) (fun i => f (v i)) := by sorry
