-- Prove2me | Theorems.hex_90.hex_d8.Thm_GlobalTheory_HermEichler_con_mul
-- name    : GlobalTheory.HermEichler.con_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:59:52.103568+00:00
-- url     : https://prove2.me/theorems/90d8c659-47ca-406c-8b3e-2144b1fb12ff
-- title:
--   Herm Eichler: con mul
-- statement:
--   The Herm Eichler construction uses the con mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L154-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L154-L162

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

theorem GlobalTheory.HermEichler.con_mul (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {ι : Matrix (Fin n) (Fin m) R} {a₁ a₂ : R}
    {v₁ v₂ : Fin m → R} (h₁ : a₁ + c a₁ + hf c J (ι *ᵥ v₁) (ι *ᵥ v₁) = 0)
    (h₂ : a₂ + c a₂ + hf c J (ι *ᵥ v₂) (ι *ᵥ v₂) = 0) :
    (a₁ + a₂ - hf c J (ι *ᵥ v₂) (ι *ᵥ v₁)) + c (a₁ + a₂ - hf c J (ι *ᵥ v₂) (ι *ᵥ v₁)) +
      hf c J (ι *ᵥ (v₁ + v₂)) (ι *ᵥ (v₁ + v₂)) = 0 := by sorry
