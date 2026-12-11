-- Prove2me | Theorems.hex_61.hex_db.Thm_Helfgott_Jq_bounds_book_v4
-- name    : Helfgott.Jq_bounds_book_v4
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T01:25:47.994795+00:00
-- url     : https://prove2.me/theorems/61db2314-2138-5ffb-94d9-f293d5c53126
-- title:
--   Per-modulus main term for the major-arc L2 mass (Helfgott Lemma 10.3.1, two-sided)
-- statement:
--   For x >= 4.9e25 and every modulus q in Qset(150000), the sum over the reduced residues b in Bset(q) of the integral of |S_eta+(alpha,x)|^2 over arc 8 150000 x q b lies between (0.63907 - 9.62e-4) mu^2(q)/phi(q) x - 3.6e-9 x and (0.64034 + 9.62e-4) mu^2(q)/phi(q) x + 2.17e-7 x, where mPhi(q) = mu^2(q)/phi(q). This is the two-sided per-modulus main term of Helfgott Lemma 10.3.1.
-- source:
--   Helfgott, https://arxiv.org/abs/1501.05438, (14.7), Lemma 10.3.1; reference TernaryGoldbach/MajorArcs/L2Major.lean, ArcsEq.lean, SumMuPhi.lean

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

theorem Jq_bounds_book_v4 {x : ℝ} (hx : (49 : ℝ) * 10 ^ 25 ≤ x) {q : ℕ} (hq : q ∈ Qset 150000) :
    0.63907 * mPhi q * x - 9.62e-4 * mPhi q * x - 3.6e-9 * x ≤
        ∑ b ∈ Bset q, ∫ y in arc 8 150000 x q b, ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2 ∧
      (∑ b ∈ Bset q, ∫ y in arc 8 150000 x q b, ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2) ≤
        0.64034 * mPhi q * x + 9.62e-4 * mPhi q * x + 2.17e-7 * x := by sorry

end Helfgott
