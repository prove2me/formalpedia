-- Prove2me | Theorems.hex_a5.hex_1f.Thm_Helfgott_sum_Qset_mPhi_bounds_book_v4
-- name    : Helfgott.sum_Qset_mPhi_bounds_book_v4
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T01:25:45.971236+00:00
-- url     : https://prove2.me/theorems/a51f5a34-6a91-5a44-b2df-122d281db0c8
-- title:
--   Numerical evaluation of the visible density sum over Qset(150000) (Helfgott 14.7 input)
-- statement:
--   The sum of mu^2(q)/phi(q) over q in Qset(150000) lies in [13.597558, 13.59756]; numerically it equals 13.59755834... . Here Qset(R) is the set of q >= 1 with qt(q) <= 2R, where qt(q) = q for even q and 2q for odd q. This is the input sum_Qset_mPhi of Helfgott (14.7).
-- source:
--   Helfgott, https://arxiv.org/abs/1501.05438, (14.7), Lemma 10.3.1; reference TernaryGoldbach/MajorArcs/L2Major.lean, ArcsEq.lean, SumMuPhi.lean

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

theorem sum_Qset_mPhi_bounds_book_v4 :
    13.597558 ≤ ∑ q ∈ Qset 150000, mPhi q ∧ ∑ q ∈ Qset 150000, mPhi q ≤ 13.59756 := by sorry

end Helfgott
