-- Prove2me | Theorems.hex_c6.hex_39.Thm_LefebvreVariations_mean_only_prophet_unit_alpha
-- name    : LefebvreVariations.mean_only_prophet_unit_alpha
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-12T01:01:41.530803+00:00
-- url     : https://prove2.me/theorems/c639136a-daf6-52ac-a531-5d0f2cc362f6
-- title:
--   Lefebvre's variations — the alpha = 1 case of inequality (A.10) in mean-only prophet inequalities
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   For $\xi \in [0,1]$ and $z > 0$, put $p^* = e^{-z}\bigl(1 - \xi + \xi e^{-z}\bigr)$ and $s = e^{-(1+\xi)z}$. Then
--
--   $$\bigl(1 + \sqrt{1 + e^{-z}}\bigr)\cdot \frac{(1+\xi)\,(p^* - s)}{1 - p^*} \;\le\; \frac{9}{64}.$$
--
--   At $\xi = 0$ and $\xi = 1$ the left side is $0$; a grid search over $\xi\in[0,1]$, $z\in(0,10)$ gives a maximum of about $0.1239$ (near $\xi \approx 1/2$, $z \approx 1.04$), below $9/64 = 0.1406$.
--
--   **Why this is a Lefebvre variation.** This is the endpoint case $\alpha = 1$ of the parametric inequality (A.10) in mean-only prophet inequalities: at $\alpha=1$ the general analytic estimate collapses to an elementary two-variable inequality in $\xi$ and $z$.
--
--   **Formalization Note.** The quantities $p^*$ and $s$ are `let`-bound in the statement; the proof substitutes $a = e^{-z}$, $u = e^{-z/2}$ and splits at $\xi = 1/2$.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). Feng, Jin, Wu, Xiang, Mean-only Prophet Inequalities, arXiv:2610.24711, Inequality (A.10) at alpha = 1 (inequality as quoted on the platform).

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 6400000

namespace LefebvreVariations

/-- The case `α = 1` of `MeanOnlyProphet.eq_A_10` (Inequality (A.10) of Feng, Jin, Wu, Xiang, *Mean-only Prophet
Inequalities*, arXiv:2610.24711): with `p∗ := e^{−z} (1 − ξ + ξ e^{−z})` and `s := e^{−(1+ξ) z}`, for `ξ ∈ [0, 1]`
and `z > 0`,
`(1 + √(1 + e^{−z})) · (1 + ξ) (p∗ − s) / (1 − p∗) ≤ 9/64`.
Source: the inequality as quoted on the platform. A grid search over `ξ ∈ [0,1]`, `z ∈ (0, 10)` gives a maximum of
about `0.1239` (at `ξ ≈ 1/2`, `z ≈ 1.04`), below `9/64 = 0.1406`; at `ξ = 0` and `ξ = 1` the left side is `0`. -/
theorem mean_only_prophet_unit_alpha (ξ z : ℝ) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hz : 0 < z) :
    let pstar := Real.exp (-1 * z) * (1 - ξ + ξ * Real.exp (-z))
    let s := Real.exp (-(1 + ξ) * z)
    (1 + Real.sqrt (1 + Real.exp (-z))) * ((1 + ξ) * (pstar - s) / (1 - pstar)) ≤ 9 / 64 := by sorry

end LefebvreVariations
