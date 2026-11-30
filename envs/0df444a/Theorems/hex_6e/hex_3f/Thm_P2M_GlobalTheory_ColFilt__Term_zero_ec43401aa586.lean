-- Prove2me | Theorems.hex_6e.hex_3f.Thm_P2M_GlobalTheory_ColFilt__Term_zero_ec43401aa586
-- name    : P2M_GlobalTheory_ColFilt__Term_zero_ec43401aa586
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:38.009307+00:00
-- url     : https://prove2.me/theorems/6e3f8a22-b1f4-5278-ba06-89f966de34e1
-- title:
--   P2 M Global Theory Col Filt  Term zero ec43401aa586: P2 M Global Theory Col Filt  Term zero ec43401aa586
-- statement:
--   The P2 M Global Theory Col Filt  Term zero ec43401aa586 construction uses the P2 M Global Theory Col Filt  Term zero ec43401aa586 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L374-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L374-L377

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

theorem P2M_GlobalTheory_ColFilt__Term_zero_ec43401aa586 (L : CochainComplex C ℤ) (p : ℤ) (h : p + 0 = p) :
    ιTerm L p 0 p h = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X p)).hom := by sorry

alias «GlobalTheory».«ColFilt».«ιTerm_zero» := P2M_GlobalTheory_ColFilt__Term_zero_ec43401aa586
