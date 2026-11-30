-- Prove2me | Theorems.hex_cd.hex_0d.Thm_GlobalTheory_EntryNormProductBound_sum_norm_entries_mul_le
-- name    : GlobalTheory.EntryNormProductBound.sum_norm_entries_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:55:17.786803+00:00
-- url     : https://prove2.me/theorems/cd0d510c-366c-4e5e-9141-1ba6af056269
-- title:
--   Entry Norm Product Bound: sum norm entries mul le
-- statement:
--   The Entry Norm Product Bound construction uses the sum norm entries mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormEntriesMulLe.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNormEntriesMulLe.lean#L5-L25

import Mathlib
import Definitions.hex_60.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNormEntriesMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EntryNormProductBound

theorem GlobalTheory.EntryNormProductBound.sum_norm_entries_mul_le {n : ℕ} {α : Type} [NormedRing α]
    (a b : Matrix (Fin n) (Fin n) α) :
    ∑ i : Fin n, ∑ j : Fin n, ‖(a * b) i j‖ ≤
      (∑ i : Fin n, ∑ j : Fin n, ‖a i j‖) * ∑ i : Fin n, ∑ j : Fin n, ‖b i j‖ := by sorry
