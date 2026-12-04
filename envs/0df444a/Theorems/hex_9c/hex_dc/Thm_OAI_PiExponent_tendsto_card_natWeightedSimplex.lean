-- Prove2me | Theorems.hex_9c.hex_dc.Thm_OAI_PiExponent_tendsto_card_natWeightedSimplex
-- name    : OAI.PiExponent.tendsto_card_natWeightedSimplex
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:01:54.260778+00:00
-- url     : https://prove2.me/theorems/9cdc9c84-b4a0-5638-b951-5e7368c80355
-- title:
--   Leading lattice count for a simplex with integral weights
-- statement:
--   For fixed positive integers $w_1,\ldots,w_d$, let $C(N)$ count nonnegative integral vectors of weighted sum at most $N$. Then $$\lim_{N\to\infty}\frac{C(N)}{N^d}=\frac{1}{d!\prod_i w_i}.$$
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/SimplexCounting.lean#L120-L152

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent

theorem OAI.PiExponent.tendsto_card_natWeightedSimplex {d : ℕ} (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) :
    Tendsto (fun N : ℕ => ((natWeightedSimplex w N).card : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 (1 / ((d.factorial : ℝ) * ∏ i, (w i : ℝ)))) := by sorry
