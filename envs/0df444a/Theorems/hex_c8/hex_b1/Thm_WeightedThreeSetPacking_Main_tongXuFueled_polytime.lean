-- Prove2me | Theorems.hex_c8.hex_b1.Thm_WeightedThreeSetPacking_Main_tongXuFueled_polytime
-- name    : WeightedThreeSetPacking.Main.tongXuFueled_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:13:29.118384+00:00
-- url     : https://prove2.me/theorems/c8b1649b-2902-596a-80cf-7109f03da4cb
-- title:
--   Polynomial-time Turing machine for the fueled Tong–Xu algorithm
-- statement:
--   The explicitly fueled Tong–Xu algorithm is computable by a multi-stack Turing machine in polynomial time, with respect to the mission's Boolean input and output encodings. Every local search in this algorithm runs for at most a polynomial number of iterations.
--
--   The remaining operations are:
--   1. enumerating exchanges of the constant radius $s_0$, i.e. $n^{3s_0+O(1)}$ candidates per iteration;
--   2. the positive-gain repair candidates and their ground unions;
--   3. exact rational arithmetic with floors for the scalings;
--   4. sorting finite sets by their encodings.
--
--   All of these take polynomial time in the binary input length, so the claim is purely about the implementation.
--
--   **Formalization Note** Uses Mathlib's `Turing.TM2ComputableInPolyTime` with `encodeInput`/`encodeOutput`.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, §4.3, proof of the polynomial-time implementation in Theorem 1.1, pp. 25–26; Algorithm 2, p. 25

import Definitions.hex_a2.hex_0c.Def_WeightedThreeSetPacking_Main_AlgorithmFueled

namespace WeightedThreeSetPacking.Main

/-- Tong and Xu, arXiv:2610.10036v1, §4.3, pp. 25–26: Turing-machine implementation of the
explicitly fueled algorithm in polynomial time. -/
theorem tongXuFueled_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput tongXuAlgorithmFueled) := by
  sorry

end WeightedThreeSetPacking.Main
