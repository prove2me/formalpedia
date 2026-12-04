-- Prove2me | Theorems.hex_81.hex_56.Thm_OAI_PiExponent_MatrixCounting_tendsto_rowCount_normalized
-- name    : OAI.PiExponent.MatrixCounting.tendsto_rowCount_normalized
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:23:47.519892+00:00
-- url     : https://prove2.me/theorems/81567604-c9a3-5922-9978-f01cdcef95db
-- title:
--   Asymptotic count of interpolation rows
-- statement:
--   Let $K$ be the number of centers, let $v_0,\theta$ be positive rational numbers, and set $w_i=\lceil\log q_i\rceil$ for $m$ integers $q_i\ge2$. As the height $H$ tends to infinity, the number of interpolation rows divided by $H^{m+1}$ tends to $$\frac{K\theta^m}{(m+1)!v_0\prod_i w_i}.$$
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Approximation/MatrixCounting.lean#L31-L62

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.MatrixCounting

theorem OAI.PiExponent.MatrixCounting.tendsto_rowCount_normalized {m : ℕ} (K : ℕ) (v0 θ : ℚ)
    (q : Fin m → ℕ) (hv0 : 0 < v0) (hθ : 0 < θ) (hq : ∀ i, 2 ≤ q i) :
    Tendsto (fun H : ℝ => rowCount K v0 θ q H / H ^ (m + 1)) atTop
      (𝓝 ((K : ℝ) * (θ : ℝ) ^ m /
        (((m + 1).factorial : ℝ) * (v0 : ℝ) * ∏ i, MatrixArithmetic.logWeights q i))) := by sorry
