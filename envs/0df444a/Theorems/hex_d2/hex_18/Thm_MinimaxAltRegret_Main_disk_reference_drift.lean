-- Prove2me | Theorems.hex_d2.hex_18.Thm_MinimaxAltRegret_Main_disk_reference_drift
-- name    : MinimaxAltRegret.Main.disk_reference_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:11.494189+00:00
-- url     : https://prove2.me/theorems/d2187ace-6c62-420a-99f4-eea0fdb5ad11
-- title:
--   Later rotations barely change the comparator loss of an epoch (Eqs. (36)-(39))
-- statement:
--   Fix any realization of the Bernoulli variables of the disk construction with $J$ epochs, and an epoch $k<J$. Let $v_k=w_{k+1}$ be the reference point after epoch $k$ and $v_J$ the final reference point, obtained from $v_k$ by the later forward rotations by $\alpha_\ell=\arccos(1-\delta_\ell)$, $\ell>k$. Then the doubled comparator loss on epoch $k$ satisfies, pathwise,
--
--   $$C_k(v_J)-C_k(v_k)\;\le\;\frac94\sqrt r+3r\;<\;\frac3{80}.$$
--
--   Since the later scales decrease geometrically, the total later rotation is at most $\frac43\sqrt{3r\delta_k}$ (Eq. (36)); this keeps every $H^{(2)}_{w_k,\delta_k}$ loss at zero and changes each $H^{(1)}_{w_k}$ loss only slightly (Eqs. (37)-(38)). This is Eq. (39).
--
--   **Formalization Note** Epochs and rounds are zero-based: epoch $j$ of the paper is `j-1` here, so `diskDelta j` $=r^j/8$ with $r=1/4096$, and epoch $j$ occupies the rounds `diskStart j`, ..., `diskStart j + diskLen j - 1`, followed by the separator round `diskStart j + diskLen j`. Directions are encoded by angles: $w=(\cos\varphi,\sin\varphi)$ is `diskDir φ`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 18-19 (PDF pp. 19-20), Eqs. (36)-(39)

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem disk_reference_drift (J : ℕ) (β : ℕ → Bool) (k : ℕ) (hk : k < J) :
    diskEpochCost J β k (diskDir (diskPhase β J)) ≤
      diskEpochCost J β k (diskDir (diskPhase β (k+1))) + 3 / 80 := by sorry
end MinimaxAltRegret.Main
