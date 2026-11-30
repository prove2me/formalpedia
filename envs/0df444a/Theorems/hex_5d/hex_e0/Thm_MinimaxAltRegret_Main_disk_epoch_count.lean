-- Prove2me | Theorems.hex_5d.hex_e0.Thm_MinimaxAltRegret_Main_disk_epoch_count
-- name    : MinimaxAltRegret.Main.disk_epoch_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:51.368844+00:00
-- url     : https://prove2.me/theorems/5de09c9f-75e6-405f-8082-781232a97c10
-- title:
--   Logarithmically many epochs fit in the horizon (Eq. (43))
-- statement:
--   Let $T\ge5$ and let $J$ be the largest number of complete epochs of the disk construction that fit in the horizon, i.e. the largest $J$ with $\tau_J=\sum_{k\le J}(n_k+1)\le T$. Then $\tau_J\le T$ and
--
--   $$c_0\log T\;\le\;\frac J{80},\qquad c_0=\frac1{80\log 65536}.$$
--
--   Since $n_k+1\le\delta_k^{-1}$, one has $\tau_j\le2/\delta_j$, hence $T<\tau_{J+1}\le16r^{-J}$ with $16/r=65536$, which gives $J\ge\log T/\log(16/r)$ (Eq. (43)). Note $\tau_1=5$, so $J\ge1$.
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`. `diskConstant` is the constant $1/(80\log 65536)$ of the mission definitions.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 19-20 (PDF pp. 20-21), the epoch count and Eq. (43)

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_epoch_count (T : ℕ) (hT : 5 ≤ T) :
    diskStart (diskEpochs T) ≤ T ∧
      diskConstant * Real.log (T : ℝ) ≤ (diskEpochs T : ℝ) / 80 := by sorry
end MinimaxAltRegret.Main
