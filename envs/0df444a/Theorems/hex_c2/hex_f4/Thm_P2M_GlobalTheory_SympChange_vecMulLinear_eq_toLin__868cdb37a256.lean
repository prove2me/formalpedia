-- Prove2me | Theorems.hex_c2.hex_f4.Thm_P2M_GlobalTheory_SympChange_vecMulLinear_eq_toLin__868cdb37a256
-- name    : P2M_GlobalTheory_SympChange_vecMulLinear_eq_toLin__868cdb37a256
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:30:07.722319+00:00
-- url     : https://prove2.me/theorems/c2f44a93-24bc-5d57-87f1-c79dc359eadf
-- title:
--   P2 M Global Theory Symp Change vec Mul Linear eq to Lin  868cdb37a256: P2 M Global Theory Symp Change vec Mul Linear eq to Lin  868cdb37a256
-- statement:
--   The P2 M Global Theory Symp Change vec Mul Linear eq to Lin  868cdb37a256 construction uses the P2 M Global Theory Symp Change vec Mul Linear eq to Lin  868cdb37a256 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEq.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSymplecticPreimageEq.lean#L12-L14

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.SympChange

theorem P2M_GlobalTheory_SympChange_vecMulLinear_eq_toLin__868cdb37a256 {g : ℕ} (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :
    Matrix.vecMulLinear A = Matrix.toLin' Aᵀ := by sorry

alias «GlobalTheory».«SympChange».«vecMulLinear_eq_toLin'» := P2M_GlobalTheory_SympChange_vecMulLinear_eq_toLin__868cdb37a256
