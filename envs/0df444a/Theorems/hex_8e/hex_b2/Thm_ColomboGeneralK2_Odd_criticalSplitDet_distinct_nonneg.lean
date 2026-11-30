-- Prove2me | Theorems.hex_8e.hex_b2.Thm_ColomboGeneralK2_Odd_criticalSplitDet_distinct_nonneg
-- name    : ColomboGeneralK2.Odd.criticalSplitDet_distinct_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:58.190631+00:00
-- url     : https://prove2.me/theorems/8eb2ff3b-e356-52ad-8274-8462bfd695f0
-- title:
--   Odd: critical Split Det distinct nonneg
-- statement:
--   The critical split determinant is nonnegative when the two knot families
--   are also distinct from one another.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplit.lean#L217-L226
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplit.lean#L217-L226

import Definitions.hex_01.hex_d3.Def_ColomboGeneralK2_OddCriticalTieFree
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.Data.Finset.Sort
import Definitions.hex_7d.hex_3f.Def_ColomboGeneralK2_OddCriticalSplit
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section

theorem ColomboGeneralK2.Odd.criticalSplitDet_distinct_nonneg {m : Nat} (hm : 3 ≤ m)
    {x : Fin (2 * m) → Real} {s u : Fin m → Real}
    (hx : StrictMono x) (hs : StrictMono s) (hu : StrictMono u)
    (hpair : Paired s u) (hcross : CrossFamilyDistinct s u) :
    0 ≤ splitDet (m - 2) x s u := by sorry
