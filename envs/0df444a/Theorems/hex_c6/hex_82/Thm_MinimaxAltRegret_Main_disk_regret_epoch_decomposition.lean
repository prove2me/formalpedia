-- Prove2me | Theorems.hex_c6.hex_82.Thm_MinimaxAltRegret_Main_disk_regret_epoch_decomposition
-- name    : MinimaxAltRegret.Main.disk_regret_epoch_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:01.751256+00:00
-- url     : https://prove2.me/theorems/c682b286-00f3-4cb8-aa14-f643fc1ea675
-- title:
--   The comparator regret decomposes over epochs (Eq. (41))
-- statement:
--   In the disk construction with $J$ complete epochs inside the horizon $T$ ($\tau_J\le T$), every loss outside the active rounds (separators and rounds after $\tau_J$) is identically zero. Hence, for every realization, every action sequence $x_0,x_1,\dots$ and every comparator $v$,
--
--   $$\sum_{t<T}\Bigl(f_t(x_t)+f_t(x_{t+1})-2f_t(v)\Bigr)\;=\;\sum_{k<J}\bigl(L_k-C_k(v)\bigr),$$
--
--   where $L_k$ is the learner's paired loss and $C_k(v)$ the doubled comparator loss on epoch $k$. Taking $v=v_J$ gives the decomposition behind Eq. (41).
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 19 (PDF p. 20), Eq. (41) and the preceding sentence

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_regret_epoch_decomposition (T J : ℕ) (hJ : diskStart J ≤ T) (β : ℕ → Bool)
    (x : ℕ → Point 2) (v : Point 2) :
    ∑ t ∈ Finset.range T, (diskLoss J β t (x t) + diskLoss J β t (x (t+1)) - 2 * diskLoss J β t v) =
      ∑ k ∈ Finset.range J, (diskEpochPlay J β k x - diskEpochCost J β k v) := by sorry
end MinimaxAltRegret.Main
