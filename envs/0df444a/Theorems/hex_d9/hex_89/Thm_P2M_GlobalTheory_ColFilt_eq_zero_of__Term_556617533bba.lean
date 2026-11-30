-- Prove2me | Theorems.hex_d9.hex_89.Thm_P2M_GlobalTheory_ColFilt_eq_zero_of__Term_556617533bba
-- name    : P2M_GlobalTheory_ColFilt_eq_zero_of__Term_556617533bba
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:40.057116+00:00
-- url     : https://prove2.me/theorems/d9893fbf-85c9-540d-b0fe-aed0764c447f
-- title:
--   P2 M Global Theory Col Filt eq zero of  Term 556617533bba: P2 M Global Theory Col Filt eq zero of  Term 556617533bba
-- statement:
--   The P2 M Global Theory Col Filt eq zero of  Term 556617533bba construction uses the P2 M Global Theory Col Filt eq zero of  Term 556617533bba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L379-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L379-L383

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}
variable [HasZeroObject C]

theorem P2M_GlobalTheory_ColFilt_eq_zero_of__Term_556617533bba {L : CochainComplex C ℤ} {p : ℤ} {h : p + 0 = p} {Y : C} {f : L.X p ⟶ Y}
    (hf : ιTerm L p 0 p h ≫ f = 0) : f = 0 := by sorry

alias «GlobalTheory».«ColFilt».«eq_zero_of_ιTerm» := P2M_GlobalTheory_ColFilt_eq_zero_of__Term_556617533bba
