-- Prove2me | Theorems.hex_a6.hex_b0.Thm_APFPaper5_K1_partyScore_book_meets_K1
-- name    : APFPaper5.K1.partyScore_book_meets_K1
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T15:05:29.702639+00:00
-- url     : https://prove2.me/theorems/a6b0d888-687f-4f0e-b2e2-b839705f96db
-- title:
--   partyScore book meets K1
-- statement:
--   Result: partyScore book meets K1. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem partyScore_book_meets_K1 (w : W → ℝ) (hw : ∀ a, 0 ≤ w a) (mark : D → W → Bool)
--       (joint : W → Bool) (hown : ∀ i, ∃ a, 0 < w a ∧ ∀ j, mark j a = decide (j = i)) :
--       IsBilinear (VP := D → ℝ) (VE := D → ℝ) (tableForm (partyScore w (keepsB mark joint))) ∧
--         FaithfulNonnegDiagonal (tableForm (partyScore w (keepsB mark joint)))
--           (LinearEquiv.refl ℝ (D → ℝ))
--   ```
--
--   Module context and limits: Party membership agrees with the supplied two-kind book listing. The faithful-diagonal results require nonnegative weights plus own positive records, or the exact kernel condition. With no joint records the party score agrees with shared cost; existence of such a book is not derived.
--
--   Source scope parameters:
--
--   ```lean
--   universe u v
--   variable {D : Type u} [Fintype D] [DecidableEq D] {W : Type v}
--   variable [Fintype W]
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K1_party_score:120; pullbacks v39; source SHA-256 d9d9d9b139282586a3fb8bd4e7845a4d9b0f58fc1fc3ed6159c6cd1779605206']

import Definitions.hex_ee.hex_6e.Def_APFPaper5_K1_PartyScore
import Theorems.hex_13.hex_ae.Thm_APFPaper5_K1_atomTable_symm
import Theorems.hex_c9.hex_e2.Thm_APFPaper5_K1_atomTable_form
import Theorems.hex_1c.hex_90.Thm_APFPaper5_K1_atomTable_nonneg
import Theorems.hex_f5.hex_af.Thm_APFPaper5_K1_record_book_table_satisfies_K1
import Definitions.hex_29.hex_2b.Def_APFPaper5_K1_table_kernel_and_support_Vocabulary
import Theorems.hex_29.hex_77.Thm_APFPaper5_K1_atomTable_form_eq_zero_iff
import Theorems.hex_7d.hex_e8.Thm_APFPaper5_K1_atomTable_faithful_iff
import Theorems.hex_24.hex_85.Thm_APFPaper5_K1_atomTable_row_eq_of_same_marks
import Theorems.hex_c8.hex_62.Thm_APFPaper5_K1_atomTable_merge_of_same_marks
import Theorems.hex_fd.hex_86.Thm_APFPaper5_K1_atomTable_eq_zero_of_disjoint
import Theorems.hex_0e.hex_30.Thm_APFPaper5_K1_card_mul_le_sum_of_private
import Theorems.hex_51.hex_30.Thm_APFPaper5_K1_sharedCost_self
import Theorems.hex_5d.hex_16.Thm_APFPaper5_K1_sharedCost_le_right
import Theorems.hex_b9.hex_58.Thm_APFPaper5_K1_sharedCost_le_left
import Theorems.hex_f7.hex_47.Thm_APFPaper5_K1_sharedCost_nonneg_iff
import Theorems.hex_0f.hex_d8.Thm_APFPaper5_K1_sharedCost_channel_ledger
import Theorems.hex_6f.hex_0c.Thm_APFPaper5_K1_sharedCost_channel_no_joint
import Theorems.hex_a9.hex_07.Thm_APFPaper5_K1_cost_is_count_times_floor

set_option autoImplicit false

namespace APFPaper5.K1
end APFPaper5.K1
open APFPaper5
open APFPaper5.K1
universe u v
variable {D : Type u} [Fintype D] [DecidableEq D] {W : Type v}





variable [Fintype W]

theorem APFPaper5.K1.partyScore_book_meets_K1 (w : W → ℝ) (hw : ∀ a, 0 ≤ w a) (mark : D → W → Bool)
    (joint : W → Bool) (hown : ∀ i, ∃ a, 0 < w a ∧ ∀ j, mark j a = decide (j = i)) :
    IsBilinear (VP := D → ℝ) (VE := D → ℝ) (tableForm (partyScore w (keepsB mark joint))) ∧
      FaithfulNonnegDiagonal (tableForm (partyScore w (keepsB mark joint)))
        (LinearEquiv.refl ℝ (D → ℝ)) := by sorry
