-- Prove2me | Theorems.hex_a6.hex_35.Thm_P2M_GlobalTheory_ColFilt__Term_ne_1dd560f21f78
-- name    : P2M_GlobalTheory_ColFilt__Term_ne_1dd560f21f78
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:53.061727+00:00
-- url     : https://prove2.me/theorems/a6354766-7dc7-5a67-8dc9-b07c31f9e946
-- title:
--   P2 M Global Theory Col Filt  Term ne 1dd560f21f78: P2 M Global Theory Col Filt  Term ne 1dd560f21f78
-- statement:
--   The P2 M Global Theory Col Filt  Term ne 1dd560f21f78 construction uses the P2 M Global Theory Col Filt  Term ne 1dd560f21f78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L385-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L385-L386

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

theorem P2M_GlobalTheory_ColFilt__Term_ne_1dd560f21f78 (L : CochainComplex C ℤ) (p k t : ℤ) (h : p + k = t) (hk : k ≠ 0) : ιTerm L p k t h = 0 := by sorry

alias «GlobalTheory».«ColFilt».«ιTerm_ne» := P2M_GlobalTheory_ColFilt__Term_ne_1dd560f21f78
