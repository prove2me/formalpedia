-- Prove2me | Theorems.hex_cb.hex_a2.Thm_OAI_PiExponent_tendsto_card_strictWeightedSimplex_scaled
-- name    : OAI.PiExponent.tendsto_card_strictWeightedSimplex_scaled
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:14:05.740681+00:00
-- url     : https://prove2.me/theorems/cba2c6af-ff96-51c1-aa59-5de75af8239c
-- title:
--   Lattice count for a strict simplex under rescaling
-- statement:
--   For fixed positive integers $w_1,\ldots,w_d$ and a positive real number $c$, let $C(H)$ count nonnegative integral vectors satisfying $\sum_i(w_i/c)a_i<H$. Then $$\lim_{H\to\infty}\frac{C(H)}{H^d}=\frac{c^d}{d!\prod_i w_i}.$$
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/SimplexCounting.lean#L228-L259

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent

theorem OAI.PiExponent.tendsto_card_strictWeightedSimplex_scaled {d : ℕ} (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun H : ℝ => ((strictWeightedSimplex (fun i => (w i : ℝ) / c) H).card : ℝ) / H ^ d)
      atTop (𝓝 ((1 / ((d.factorial : ℝ) * ∏ i, (w i : ℝ))) * c ^ d)) := by sorry
