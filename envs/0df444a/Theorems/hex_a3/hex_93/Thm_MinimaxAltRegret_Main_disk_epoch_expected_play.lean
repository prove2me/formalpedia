-- Prove2me | Theorems.hex_a3.hex_93.Thm_MinimaxAltRegret_Main_disk_epoch_expected_play
-- name    : MinimaxAltRegret.Main.disk_epoch_expected_play
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:47.809532+00:00
-- url     : https://prove2.me/theorems/a39344df-9410-54c5-aba4-fb3594ad29f1
-- title:
--   Expected paired loss of an epoch is at least n_j p_j / 2 (Eq. (32))
-- statement:
--   Consider the oblivious random environment of Lemma B.1 with $J$ complete epochs inside the horizon $T$ (so $\tau_J\le T$): all Bernoulli variables are drawn before play, and in round $t$ of epoch $k$ the loss is $H^{(2)}_{w_k,\delta_k}$ with probability $p_k$ and $H^{(1)}_{w_k}$ otherwise, where the reference direction $w_k$ depends only on earlier epochs. Let $x_t$ be the actions of an arbitrary (possibly randomized) learner on the unit disk, where $x_t$ depends only on its seed and on the losses of rounds before $t$. Then for every epoch $k<J$, the learner's paired loss $L_k=\sum_{t\in I_k}\bigl(f_t(x_t)+f_t(x_{t+1})\bigr)$ satisfies
--
--   $$\mathbb E[L_k]\ \ge\ \frac{n_k\,p_k}{2},$$
--
--   the expectation being over the environment and the learner's randomness.
--
--   This is Eq. (32): each active round contributes at least $p_k/2$ by the one-round bound, and the second term is nonnegative.
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`. The expectation over the environment is the finite sum over outcome vectors $b\in\{0,1\}^T$ with weights `diskWeight J T b`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 17 (PDF p. 18), Eq. (32) and the preceding paragraph

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_epoch_expected_play (T J : ℕ) (hJ : diskStart J ≤ T) (k : ℕ) (hk : k < J)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (learner : HistoryLearner unitDisk (Point 2 → ℝ) Ω) :
    (diskLen k : ℝ) * diskProb k / 2 ≤
      ∑ b : Fin T → Bool, diskWeight J T b *
        ∫ ω, diskEpochPlay J (diskBits T b) k
          (fun t => (response learner (diskLoss J (diskBits T b)) t ω).val) ∂μ := by sorry
end MinimaxAltRegret.Main
