-- Prove2me | Theorems.hex_c1.hex_ae.Thm_ColomboGeneralK2_Odd_bigRowGap_diagonalSupported
-- name    : ColomboGeneralK2.Odd.bigRowGap_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:46.433866+00:00
-- url     : https://prove2.me/theorems/c1ae95a9-02b3-40a7-89ce-1545e0c3f54d
-- title:
--   Odd: big Row Gap diagonal Supported
-- statement:
--   The row version of the first Pluecker big branch is supported when every
--   selected subdiagonal entry is positive.  At the inserted row, both bounding
--   selected rows already lie in the same fixed column interval.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1023-L1078
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1023-L1078

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.bigRowGap_diagonalSupported
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hsub : ∀ t : Fin (n + 1),
      0 < A (rows t.succ) (cols t.castSucc))
    (i : Fin (n + 1))
    (hgap : (rows i.castSucc : Nat) + 1 < (rows i.succ : Nat)) :
    DiagonalSupported S
      ((Fin.succOrderEmb (n + 2)).comp (insertGapOrderEmb rows i hgap)) cols := by sorry
