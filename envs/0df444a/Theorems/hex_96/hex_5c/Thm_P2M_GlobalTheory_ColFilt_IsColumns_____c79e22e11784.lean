-- Prove2me | Theorems.hex_96.hex_5c.Thm_P2M_GlobalTheory_ColFilt_IsColumns_____c79e22e11784
-- name    : P2M_GlobalTheory_ColFilt_IsColumns_____c79e22e11784
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:50.653765+00:00
-- url     : https://prove2.me/theorems/965c9b75-5a6d-5860-aa25-1407677c2740
-- title:
--   P2 M Global Theory Col Filt Is Columns     c79e22e11784: P2 M Global Theory Col Filt Is Columns     c79e22e11784
-- statement:
--   The P2 M Global Theory Col Filt Is Columns     c79e22e11784 construction uses the P2 M Global Theory Col Filt Is Columns     c79e22e11784 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L229-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveTotalOfColumns.lean#L229-L240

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

theorem P2M_GlobalTheory_ColFilt_IsColumns_____c79e22e11784 (hK : IsColumns K Col ι) {p n m n' m' : ℤ} (hn : n + p = n') (hm : m + p = m') (h : n + 1 = m)
    {α : Cochain K I n} {p₀ : ℤ} (hp : p₀ ≤ p) (hα : α ∈ van ι I p₀ n) :
    restr ι I p m m' hm (δ n m α) = δ n' m' (restr ι I p n n' hn α) := by sorry

alias «GlobalTheory».«ColFilt».«IsColumns».«ι_δ» := P2M_GlobalTheory_ColFilt_IsColumns_____c79e22e11784
