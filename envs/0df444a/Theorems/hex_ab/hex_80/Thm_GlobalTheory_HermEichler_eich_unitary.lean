-- Prove2me | Theorems.hex_ab.hex_80.Thm_GlobalTheory_HermEichler_eich_unitary
-- name    : GlobalTheory.HermEichler.eich_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:59:10.197539+00:00
-- url     : https://prove2.me/theorems/ab80935b-4cf5-43fd-8873-729a15659a1b
-- title:
--   Herm Eichler: eich unitary
-- statement:
--   The Herm Eichler construction uses the eich unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L102-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L102-L115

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
variable {c J}

theorem GlobalTheory.HermEichler.eich_unitary (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {x : Fin n → R} {ι : Matrix (Fin n) (Fin m) R}
    (hxx : hf c J x x = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) {a : R} {v : Fin m → R}
    (ha : a + c a + hf c J (ι *ᵥ v) (ι *ᵥ v) = 0) :
    (eich c J x ι a v)ᵀ * J * (eich c J x ι a v).map c = J := by sorry
