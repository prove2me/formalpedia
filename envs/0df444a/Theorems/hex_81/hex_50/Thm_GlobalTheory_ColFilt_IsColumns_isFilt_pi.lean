-- Prove2me | Theorems.hex_81.hex_50.Thm_GlobalTheory_ColFilt_IsColumns_isFilt_pi
-- name    : GlobalTheory.ColFilt.IsColumns.isFilt_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:47.484846+00:00
-- url     : https://prove2.me/theorems/815012d1-96dc-5e8a-8bb1-46d3527adb76
-- title:
--   Is Columns: is Filt pi
-- statement:
--   The Is Columns construction uses the is Filt pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L298-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L298-L316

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

theorem GlobalTheory.ColFilt.IsColumns.isFilt_pi (hK : IsColumns K Col ι) [Finite J] [∀ j, (Ij j).IsStrictlyGE 0] :
    IsFilt (dPi K Ij e) (fun p => dPi (Col p) Ij e) (vanPi ι Ij e) (restrPi ι Ij e) := by sorry
