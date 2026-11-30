-- Prove2me | Theorems.hex_ab.hex_20.Thm_P2M_GlobalTheory_HermEichler_eich_mulVec___60afe4c2f505
-- name    : P2M_GlobalTheory_HermEichler_eich_mulVec___60afe4c2f505
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:55:32.505992+00:00
-- url     : https://prove2.me/theorems/ab20be63-605b-5fcc-916b-b9d5bc966100
-- title:
--   P2 M Global Theory Herm Eichler eich mul Vec   60afe4c2f505: P2 M Global Theory Herm Eichler eich mul Vec   60afe4c2f505
-- statement:
--   The P2 M Global Theory Herm Eichler eich mul Vec   60afe4c2f505 construction uses the P2 M Global Theory Herm Eichler eich mul Vec   60afe4c2f505 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L131-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L131-L133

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

theorem P2M_GlobalTheory_HermEichler_eich_mulVec___60afe4c2f505 {x : Fin n → R} {ι : Matrix (Fin n) (Fin m) R} (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (a : R)
    (v z : Fin m → R) : eich c J x ι a v *ᵥ (ι *ᵥ z) = ι *ᵥ z + (-hf c J (ι *ᵥ z) (ι *ᵥ v)) • x := by sorry

alias «GlobalTheory».«HermEichler».«eich_mulVec_ι» := P2M_GlobalTheory_HermEichler_eich_mulVec___60afe4c2f505
