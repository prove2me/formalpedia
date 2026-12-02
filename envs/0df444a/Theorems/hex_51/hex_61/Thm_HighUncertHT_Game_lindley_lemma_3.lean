-- Prove2me | Theorems.hex_51.hex_61.Thm_HighUncertHT_Game_lindley_lemma_3
-- name    : HighUncertHT.Game.lindley_lemma_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:39:19.418348+00:00
-- url     : https://prove2.me/theorems/51614822-089e-58f0-b1ea-ed0a7e7f1888
-- title:
--   Lemma 3 for the Lindley process: $E[\max_{k\le K} (W^n_k)^2] \le c(K/n+1)^2$
-- statement:
--   This is the second-moment bound for the Lindley process $W^n$ of §7 that is used in the last step of the proof of the lower bound (p. 37: "by Lemma 3, $P(\|\tilde W^n\|_t \ge x) \le \dots$, $E[u^2(\tilde W^n_\tau)] \le c(t+1)^2$").
--
--   Let $W^n_0 = 0$ and $W^n_k = \max\big(W^n_{k-1} + n^{-1/2}(J^{\mathrm{tot},n}_k - 1), 0\big)$ for $k \ge 1$, where $J^{\mathrm{tot},n}_k = \sum_\ell J^{\ell n}_k$ is the total size of the jobs arriving at time $k/n$. There is a constant $c < \infty$, depending only on the model, such that for every $n \ge 1$, every admissible control $a^n \in \mathcal A^n$ of the adversary and every $K \in \mathbb N$,
--
--   $$
--   E\Big[\Big(\max_{0 \le k \le K} W^n_k\Big)^2\Big] \le c\,\Big(\frac{K}{n} + 1\Big)^2 .
--   $$
--
--   The bound is uniform in $n$ and in the adversary's control. It combines the comparison (57), $|\hat W^{\mathrm{tot},n}_t - W^n_{\lfloor nt\rfloor}| \le 2n^{-1/2}$, with Lemma 3 applied to the nonpreemptive $c\mu$ strategy. It provides the uniform integrability needed to localize and truncate the discrete-time verification arguments of §6–§7.
--
--   **Formalization Note** The expectation is a lower Lebesgue integral of $\max_{k\le K} W^n_k$ (embedded in $[0,\infty]$), squared; $W^n_k$ is `lindley n ω k`, where coordinate $k \ge 1$ of the job-size sequence $\omega$ is $J^n_k$.
-- source:
--   Atar, Castiel, Shadmi, Scheduling in the High Uncertainty Heavy Traffic Regime, arXiv:2204.05733v1, §7, p. 37 (bound on E[u^2(W~_tau)] via Lemma 3), combined with (57) p. 31 and Lemma 3 p. 17

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley

namespace HighUncertHT.Game

open MeasureTheory

theorem lindley_lemma_3 {L : ℕ} (S : Setting L) :
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ f : AdversaryControl S n, ∀ K : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (fun k => lindley n ω k)) ^ 2 ∂f.law ≤ ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2) := by sorry

end HighUncertHT.Game
