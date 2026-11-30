-- Prove2me | Theorems.hex_51.hex_a3.Thm_MinimaxAltRegret_Main_disk_epoch_gap_numeric
-- name    : MinimaxAltRegret.Main.disk_epoch_gap_numeric
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:26.095798+00:00
-- url     : https://prove2.me/theorems/51a3ce22-49f0-56f7-ac5d-beeef949c2e4
-- title:
--   The per-epoch gap exceeds 1/20 (Eqs. (34)-(35))
-- statement:
--   For every epoch $j$ of the disk construction, with $\delta_j=r^{j-1}/8$, $r=1/4096$, $p_j=\delta_j/(1+\delta_j)$ and $n_j=\lfloor 1/(2p_j)\rfloor$,
--
--   $$\frac{n_jp_j}{2}-n_j\delta_j\Bigl((1-p_j)-(1-p_j)^{n_j}\Bigr)\;\ge\;\frac1{20}.$$
--
--   The left side equals $\frac{n_jp_j}{2}\bigl(2(1-p_j)^{n_j-1}-1\bigr)$, with $n_jp_j\in[1/3,1/2]$ and $(1-p_j)^{n_j-1}\ge e^{-n_jp_j}$; this is Eq. (35), the constant expected loss gap of every epoch.
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 18-19 (PDF p. 19), Eqs. (34)-(35)

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_epoch_gap_numeric (k : ℕ) :
    (1 : ℝ) / 20 ≤ (diskLen k : ℝ) * diskProb k / 2 -
      (diskLen k : ℝ) * diskDelta k * ((1 - diskProb k) - (1 - diskProb k) ^ (diskLen k)) := by sorry
end MinimaxAltRegret.Main
