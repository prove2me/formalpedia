-- Prove2me | Theorems.hex_6b.hex_70.Thm_APFPaper5_K1_Twins_pair_is_counted
-- name    : APFPaper5.K1.Twins.pair_is_counted
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T16:29:06.387199+00:00
-- url     : https://prove2.me/theorems/6b70d520-41b6-4328-88ed-d7107dc8cdb8
-- title:
--   pair is counted
-- statement:
--   Result: pair is counted. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem pair_is_counted : LedgerCounted ledger (fun _ => True) 2 (fun i : Fin 2 => i)
--   ```
--
--   Module context and limits: The Twins ledger satisfies B05, singleton floor and earlier LedgerCounted but has a degenerate party score. It fails the stronger Counted definition with own paid records. Other declared forms and physical realization are not checked.
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K1_twins_same_records:232; pullbacks v39; source SHA-256 4947d29785facbbbf72c6ffafa3db80c95241039017a85b271de766684e47b02']

import Definitions.hex_c5.hex_a9.Def_APFPaper5_K1_twins_same_records_Vocabulary
import Theorems.hex_98.hex_88.Thm_APFPaper5_K1_partyScore_meets_K1_of_own_record
import Theorems.hex_28.hex_a3.Thm_APFPaper5_K1_memberNeeds_subset_familyNeeds_explicit
import Theorems.hex_7e.hex_46.Thm_APFPaper5_K1_familyNeeds_eq_of_exactly_served_explicit
import Theorems.hex_e5.hex_5b.Thm_APFPaper5_K1_ledger_party_score_meets_K1_explicit
import Theorems.hex_d6.hex_76.Thm_APFPaper5_K1_ledger_counted_family_party_score_satisfies_K1_explicit
import Definitions.hex_29.hex_2b.Def_APFPaper5_K1_table_kernel_and_support_Vocabulary
import Theorems.hex_29.hex_77.Thm_APFPaper5_K1_atomTable_form_eq_zero_iff
import Theorems.hex_7d.hex_e8.Thm_APFPaper5_K1_atomTable_faithful_iff
import Theorems.hex_24.hex_85.Thm_APFPaper5_K1_atomTable_row_eq_of_same_marks
import Theorems.hex_c8.hex_62.Thm_APFPaper5_K1_atomTable_merge_of_same_marks
import Theorems.hex_fd.hex_86.Thm_APFPaper5_K1_atomTable_eq_zero_of_disjoint
import Theorems.hex_0e.hex_30.Thm_APFPaper5_K1_card_mul_le_sum_of_private
import Theorems.hex_dd.hex_48.Thm_APFPaper1_Source_familyCost_nonneg
import Theorems.hex_c4.hex_3c.Thm_APFPaper1_Source_familyCost_mono
import Definitions.hex_ba.hex_bb.Def_APF_B05_DeclaredInput_r2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option autoImplicit false

theorem APFPaper5.K1.Twins.pair_is_counted :
@APFPaper5.K1.LedgerCounted.{0, 0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
  APFPaper5.K1.Twins.Prot (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
  (instDecidableEqFin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
  (instDecidableEqFin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) APFPaper5.K1.Twins.ledger
  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => True)
  (@OfNat.ofNat.{0} Real (nat_lit 2)
    (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
      (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
        (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => i := by sorry
