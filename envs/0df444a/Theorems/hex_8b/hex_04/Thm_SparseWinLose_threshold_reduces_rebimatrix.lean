-- Prove2me | Theorems.hex_8b.hex_04.Thm_SparseWinLose_threshold_reduces_rebimatrix
-- name    : SparseWinLose.threshold_reduces_rebimatrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:27:43.299485+00:00
-- url     : https://prove2.me/theorems/8b04847d-d49d-5837-aabd-d72769d948cc
-- title:
--   Threshold games reduce to $\frac{1}{240m}$-ReBimatrix$(m)$
-- statement:
--   This is the reduction behind Theorem 2 of the paper, instantiated at a fixed approximation through threshold games.
--
--   Let $\mathrm{Thr}$ be the problem of finding a $\kappa$-threshold solution, $\kappa=1/12$, of a threshold graph whose vertices have in- and out-degree at most two (`HZTractability.ThresholdDeg2 (1/12)`, which is PPAD-hard: it is reached from End-of-Line). Let $\varepsilon$-ReBimatrix$(m)$ be the problem of Definition 5.2: given an $m\times m$ bimatrix game of the restricted class, find an $\varepsilon(m)$-WSNE. Then
--   $$
--   \mathrm{Thr}\ \le_p\ \varepsilon\text{-ReBimatrix}(m)\qquad\text{with}\qquad \varepsilon(m)=\frac{1}{240\,m}.
--   $$
--
--   The reduction maps a threshold graph $H$ on $n_0$ vertices to the restricted polymatrix game $\mathcal P(H)$ with $n=2n_0$ players on each side, and then to the $m\times m$ bimatrix game of Theorem 2, $m=3n+2$, with $K=8$ and $N=2n+2$. By Lemmas 2–4, an $\varepsilon$-WSNE of the bimatrix game with $\varepsilon=\delta/(3KN)$ yields a $\delta$-WSNE of $\mathcal P(H)$; with $\delta=1/10$ we have $\delta/(3KN)=1/(240N)\ge 1/(240m)$. A $\tfrac1{10}$-WSNE of $\mathcal P(H)$ yields a $\tfrac1{12}$-threshold solution of $H$.
--
--   **Formalization Note** This replaces the PureCircuit-based Theorem 1 by the threshold-game bridge `SparseWinLose.Bridge.thr_sol`, which suffices for the inverse-polynomial hardness of Theorem 6 and Corollary 1.
-- source:
--   arXiv:2602.18380v2, Theorem 2 and its proof, pp. 11-14 (PDF 13-16), with delta = 1/10, K = 8, N = 2n+2, eps = delta/(3KN); threshold games: Panageas-Shein-Taherijam-Vazirani, Definition 2.1.

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_b7.hex_78.Def_HZTractability_ThresholdDeg2
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose
theorem threshold_reduces_rebimatrix :
    CardinalMatching.SearchReduces (HZTractability.ThresholdDeg2 (1 / 12))
      (ReBimatrix (fun m => 1 / (240 * (m : ℝ)))) := by sorry
end SparseWinLose
