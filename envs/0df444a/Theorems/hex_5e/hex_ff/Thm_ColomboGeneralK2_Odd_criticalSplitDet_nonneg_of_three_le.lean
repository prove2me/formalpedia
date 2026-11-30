-- Prove2me | Theorems.hex_5e.hex_ff.Thm_ColomboGeneralK2_Odd_criticalSplitDet_nonneg_of_three_le
-- name    : ColomboGeneralK2.Odd.criticalSplitDet_nonneg_of_three_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:56.918857+00:00
-- url     : https://prove2.me/theorems/5eff971e-e7ac-593f-8610-4ac011a1ad52
-- title:
--   Odd: critical Split Det nonneg of three le
-- statement:
--   For every critical degree `m - 2` with `m ≥ 3`, a strictly ordered paired
--   split determinant is nonnegative.  Cross-family ties are removed by a common
--   positive shift of the right family and restored by continuity.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplit.lean#L257-L305
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplit.lean#L257-L305

import Definitions.hex_01.hex_d3.Def_ColomboGeneralK2_OddCriticalTieFree
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.Data.Finset.Sort
import Definitions.hex_7d.hex_3f.Def_ColomboGeneralK2_OddCriticalSplit
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section

theorem ColomboGeneralK2.Odd.criticalSplitDet_nonneg_of_three_le {m : Nat} (hm : 3 ≤ m)
    {x : Fin (2 * m) → Real} {s u : Fin m → Real}
    (hx : StrictMono x) (hs : StrictMono s) (hu : StrictMono u)
    (hpair : Paired s u) :
    0 ≤ splitDet (m - 2) x s u := by sorry
