-- Prove2me | Theorems.hex_4a.hex_73.Thm_ColomboGeneralK2_Odd_PairedSplitNonnegative_groupedSplitMatrix_det_nonnegative
-- name    : ColomboGeneralK2.Odd.PairedSplitNonnegative.groupedSplitMatrix_det_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:00.587203+00:00
-- url     : https://prove2.me/theorems/4a73c0b4-b7b6-5347-aeff-f17568fac205
-- title:
--   Paired Split Nonnegative: grouped Split Matrix det nonnegative
-- statement:
--   Every diagonal grouped split determinant is nonnegative under the paired
--   split hypothesis.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L114-L139
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddPairedSplitLimit.lean#L114-L139

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section

theorem ColomboGeneralK2.Odd.PairedSplitNonnegative.groupedSplitMatrix_det_nonnegative
    {m : Nat} {r : Nat} {x : Fin (2 * m) → Real} {t : Fin m → Real}
    (hSplit : PairedSplitNonnegative r x) (ht : StrictMono t) :
    0 ≤ (groupedSplitMatrix r x t).det := by sorry
