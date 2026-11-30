-- Prove2me | Theorems.hex_93.hex_34.Thm_ColomboGeneralK2_Odd_rowGap_plucker_step
-- name    : ColomboGeneralK2.Odd.rowGap_plucker_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:38.015586+00:00
-- url     : https://prove2.me/theorems/933479ca-979d-545e-9dbc-de38fb722fd5
-- title:
--   Odd: row Gap plucker step
-- statement:
--   The natural Pluecker step for a row gap, obtained by feeding the
--   transpose of the extended selected matrix to the rectangular frame identity.
--   All recursive signs remain signs of minors of the original matrix and use the
--   original support structure.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L902-L1018
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L902-L1018

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.rowGap_plucker_step
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (i : Fin (n + 1))
    (hgap : (rows i.castSucc : Nat) + 1 < (rows i.succ : Nat))
    (hDsup : DiagonalSupported S
      ((OddPlucker.commonColEmb (gapSlot i)).comp
        (insertGapOrderEmb rows i hgap))
      ((OddPlucker.middleEmb n).comp cols))
    (hdenSup : DiagonalSupported S
      ((OddPlucker.interiorEmb n).comp
        (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols))
    (hsmallSup : DiagonalSupported S
      ((OddPlucker.smallJOneEmb (gapSlot i) (by
        change (i : Nat) + 1 < n + 2
        omega)).comp (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols))
    (hbigSup : DiagonalSupported S
      ((Fin.succOrderEmb (n + 2)).comp
        (insertGapOrderEmb rows i hgap)) cols)
    (hcrossSmallSup : DiagonalSupported S
      ((OddPlucker.smallJLastEmb (gapSlot i)).comp
        (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols))
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols)
    (hSame : ∀ (subRows : Fin (n + 2) ↪o Fin r),
      embeddingDispersion subRows < embeddingDispersion rows →
      DiagonalSupported S subRows cols →
        0 < matrixMinor A subRows cols) :
    0 < matrixMinor A rows cols := by sorry
