-- Prove2me | Theorems.hex_9a.hex_c0.Thm_ColomboGeneralK2_Odd_smallJLast_gap_diagonalSupported
-- name    : ColomboGeneralK2.Odd.smallJLast_gap_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:16.987065+00:00
-- url     : https://prove2.me/theorems/9ac0f199-f933-5711-abb2-b8d8d32dc74d
-- title:
--   Odd: small JLast gap diagonal Supported
-- statement:
--   The Odd construction uses the small JLast gap diagonal Supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L652-L667
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L652-L667

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.smallJLast_gap_diagonalSupported
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsuper : ∀ t : Fin (n + 1),
      0 < A (rows t.castSucc) (cols t.succ))
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    DiagonalSupported S ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.smallJLastEmb (gapSlot i)).comp
        (insertGapOrderEmb cols i hgap)) := by sorry
