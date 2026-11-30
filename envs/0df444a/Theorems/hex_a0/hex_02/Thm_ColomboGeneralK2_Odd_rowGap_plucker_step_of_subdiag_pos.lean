-- Prove2me | Theorems.hex_a0.hex_02.Thm_ColomboGeneralK2_Odd_rowGap_plucker_step_of_subdiag_pos
-- name    : ColomboGeneralK2.Odd.rowGap_plucker_step_of_subdiag_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:42.89586+00:00
-- url     : https://prove2.me/theorems/a0022d8f-7d6e-53a8-a1c9-d5c8efa9d752
-- title:
--   Odd: row Gap plucker step of subdiag pos
-- statement:
--   The row-gap step with all branch-support premises discharged from the
--   target diagonal and a positive selected subdiagonal.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1082-L1131
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1082-L1131

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.rowGap_plucker_step_of_subdiag_pos
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hsub : ∀ t : Fin (n + 1),
      0 < A (rows t.succ) (cols t.castSucc))
    (i : Fin (n + 1))
    (hgap : (rows i.castSucc : Nat) + 1 < (rows i.succ : Nat))
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols)
    (hSame : ∀ (subRows : Fin (n + 2) ↪o Fin r),
      embeddingDispersion subRows < embeddingDispersion rows →
      DiagonalSupported S subRows cols →
        0 < matrixMinor A subRows cols) :
    0 < matrixMinor A rows cols := by sorry
