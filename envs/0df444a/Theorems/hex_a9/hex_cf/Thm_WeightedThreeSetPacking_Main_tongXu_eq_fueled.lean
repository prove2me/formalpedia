-- Prove2me | Theorems.hex_a9.hex_cf.Thm_WeightedThreeSetPacking_Main_tongXu_eq_fueled
-- name    : WeightedThreeSetPacking.Main.tongXu_eq_fueled
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:56:51.498264+00:00
-- url     : https://prove2.me/theorems/a9cf48f3-e63a-4f98-be3e-191bcba0037c
-- title:
--   The Tong–Xu local searches finish within polynomial fuel
-- statement:
--   The Tong–Xu algorithm computes the same output as its variant in which every local search is cut off after an explicit polynomial number of steps:
--   $$\texttt{tongXuAlgorithm}=\texttt{tongXuAlgorithmFueled}.$$
--
--   1. **Phase I.** With $n$ input sets, the residual square local search of the polynomial wrapper performs at most $3n^5$ improving exchanges. The scaled weights $\bar w=\lfloor\lambda w\rfloor$ are integers in $[0,n^2/(\alpha-1)]$, because the greedy packing contains a heaviest residual set. Each improvement therefore raises the integer potential $\bar w^2(A)\le n^5/(\alpha-1)^2$ by at least $1$.
--   2. **Phase II.** The scaled Berman search on an auxiliary family $\mathcal E$ performs at most $121|\mathcal E|^3$ improvements. Its scaled weights are integers in $[1,11|\mathcal E|]$, since the auxiliary weights are positive.
--
--   This is the iteration-count half of the polynomial-time claim of Theorem 1.1.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, §4.3, proof of the polynomial-time implementation in Theorem 1.1, pp. 25–26 (Phase I iteration bound n^5/(α−1)^2; Phase II scaling with η = 1/11)

import Definitions.hex_a2.hex_0c.Def_WeightedThreeSetPacking_Main_AlgorithmFueled

namespace WeightedThreeSetPacking.Main

/-- Tong and Xu, arXiv:2610.10036v1, §4.3, pp. 25–26: the polynomial iteration bounds
(the explicit fuels are never exhausted). -/
theorem tongXu_eq_fueled : tongXuAlgorithm = tongXuAlgorithmFueled := by sorry

end WeightedThreeSetPacking.Main
