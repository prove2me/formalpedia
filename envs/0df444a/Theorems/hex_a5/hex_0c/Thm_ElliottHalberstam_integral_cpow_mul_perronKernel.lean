-- Prove2me | Theorems.hex_a5.hex_0c.Thm_ElliottHalberstam_integral_cpow_mul_perronKernel
-- name    : ElliottHalberstam.integral_cpow_mul_perronKernel
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:00:36.850227+00:00
-- url     : https://prove2.me/theorems/a50c7bf7-9d48-524f-8abb-d9ef5cde3606
-- title:
--   The smoothed Perron formula
-- statement:
--   For $c \ge 1$ and $w > 0$,
--   $$\int_{\mathbb{R}} w^{\,c + 2\pi i\xi}\,K_c(\xi)\,d\xi = \begin{cases} 1 - 1/w, & w \ge 1,\\ 0, & w < 1,\end{cases}$$
--   where $K_c(\xi) = \dfrac{1}{(c + 2\pi i\xi)(c + 1 + 2\pi i\xi)}$ (`perronKernel`).
--
--   _Role:_ detects the condition $n \le y$ with the weight $1 - n/y$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PerronKernel.lean#L135-L163

import Mathlib
import Definitions.hex_b1.hex_b6.Def_EH_PerronKernel

open MeasureTheory Complex Real Set Filter FourierTransform
open ElliottHalberstam

theorem ElliottHalberstam.integral_cpow_mul_perronKernel {c : ℝ} (hc : 1 ≤ c) {w : ℝ} (hw : 0 < w) :
    ∫ ξ : ℝ, (w : ℂ) ^ ((c : ℂ) + 2 * π * ξ * I) * perronKernel c ξ
      = if 1 ≤ w then ((1 - 1 / w : ℝ) : ℂ) else 0 := by sorry
