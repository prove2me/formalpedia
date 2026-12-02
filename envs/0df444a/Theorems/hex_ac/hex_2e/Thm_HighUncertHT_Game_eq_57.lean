-- Prove2me | Theorems.hex_ac.hex_2e.Thm_HighUncertHT_Game_eq_57
-- name    : HighUncertHT.Game.eq_57
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:12:28.617874+00:00
-- url     : https://prove2.me/theorems/ac2eaa03-d933-57cf-82b1-41cd24ac2b29
-- title:
--   (57): the workload is within $2n^{-1/2}$ of the Lindley process $W^n_{\lfloor nt\rfloor}$
-- statement:
--   This is the pathwise comparison (57) of §7 between the scaled total workload and the pure-jump Lindley process $W^n_k$ of (58).
--
--   Fix $n \ge 1$, an admissible strategy $\beta \in \mathbb B^n$ of the server controller, and a sample path $a = (\pi_k, J_k)_{k \ge 1}$ of the adversary's control in $\underline{\mathcal A}^n$. Let $\hat W^{\mathrm{tot},n}_t = \sum_\ell n^{-1/2}\big(A^{\ell n}_t - n B^{\ell n}_t\big)$ be the scaled total workload under the effort $B^n = \beta(a)$, and let $W^n_k$ be the Lindley recursion driven by the total job sizes,
--
--   $$
--   W^n_0 = 0, \qquad W^n_k = \max\Big(W^n_{k-1} + n^{-1/2}\Big(\sum_{\ell=1}^L J^{\ell n}_k - 1\Big),\, 0\Big), \quad k \ge 1 .
--   $$
--
--   Then for every $t \ge 0$,
--
--   $$
--   \big|\hat W^{\mathrm{tot},n}_t - W^n_{\lfloor nt \rfloor}\big| \le \frac{2}{\sqrt n}.
--   $$
--
--   The workload is the Skorokhod reflection $\Gamma_1$ of $n^{-1/2}(A^{\mathrm{tot},n}_t - nt)$ (work conservation (12)), while $W^n_{\lfloor nt\rfloor}$ is the reflection of the piecewise-constant path $n^{-1/2}\sum_{j \le \lfloor nt\rfloor}(J^{\mathrm{tot},n}_j - 1)$. The two driving paths differ by at most $n^{-1/2}$, and the map $\Gamma_1$ is $2$-Lipschitz in the sup norm. This estimate lets one replace the cost functional $E\int_0^\infty e^{-t}\hat W^{\mathrm{tot},n}_t\,dt$ by a functional of the discrete-time Markov chain $W^n$, which is the object of the verification arguments of §6–§7.
--
--   **Formalization Note** The control path is 0-based: entry $i$ of `a` carries the job sizes $J_{i+1}$, so the Lindley recursion is driven by `fun k => (a (k - 1)).2` (only indices $k \ge 1$ are read).
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the High Uncertainty Heavy Traffic Regime, arXiv:2204.05733v1, §7, pp. 31–32, eq. (57) and the Lindley form (58) of W^n_k = W~^n_{k/n}

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_2c.hex_d9.Def_HighUncertHT_Game_Skorokhod
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley

namespace HighUncertHT.Game

theorem eq_57 {L : ℕ} (S : Setting L) (n : ℕ) (hn : 1 ≤ n)
    (β : ControlPath L → EffortPath L) (hβ : β ∈ admissibleStrategies S n)
    (a : ControlPath L) (ha : a ∈ pathSpace S n) (t : ℝ) (ht : 0 ≤ t) :
    |scaledTotalWorkload n a (β a) t - lindley n (fun k => (a (k - 1)).2) ⌊(n : ℝ) * t⌋₊| ≤
      2 / Real.sqrt n := by sorry

end HighUncertHT.Game
