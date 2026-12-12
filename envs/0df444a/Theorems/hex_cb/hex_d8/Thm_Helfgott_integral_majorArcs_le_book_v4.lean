-- Prove2me | Theorems.hex_cb.hex_d8.Thm_Helfgott_integral_majorArcs_le_book_v4
-- name    : Helfgott.integral_majorArcs_le_book_v4
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T01:25:49.350384+00:00
-- url     : https://prove2.me/theorems/cbd85329-2de4-5dcf-9004-b554f281fddb
-- title:
--   Covering direction: major-arc integral bounded by the per-modulus arc sum (Helfgott 14.7)
-- statement:
--   For x > 0, the integral of |S_eta+(alpha,x)|^2 over (0,1] intersect the major arcs M(8,150000;x) is at most the double sum over q in Qset(150000) and reduced residues b in Bset(q) of the integral over arc 8 150000 x q b. The arcs overlap, so this is the covering (upper) bound, not an equality.
-- source:
--   Helfgott, https://arxiv.org/abs/1501.05438, (14.7), Lemma 10.3.1; reference TernaryGoldbach/MajorArcs/L2Major.lean, ArcsEq.lean, SumMuPhi.lean

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

theorem integral_majorArcs_le_book_v4 {x : ℝ} (hx : 0 < x) :
    (∫ alpha in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x, ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x alpha‖ ^ 2) ≤
      ∑ q ∈ Qset 150000, ∑ b ∈ Bset q,
        ∫ y in arc 8 150000 x q b, ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2 := by sorry

end Helfgott
