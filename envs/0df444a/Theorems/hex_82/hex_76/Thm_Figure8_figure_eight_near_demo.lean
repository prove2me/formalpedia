-- Prove2me | Theorems.hex_82.hex_76.Thm_Figure8_figure_eight_near_demo
-- name    : Figure8.figure_eight_near_demo
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-12T20:00:49.893729+00:00
-- url     : https://prove2.me/theorems/82763014-df47-52c3-afb8-4ff7983f2561
-- title:
--   The figure-eight choreography is within 1/100 of the demo curve
-- statement:
--   Let $\mathrm{demoCurve} : \mathbb{R} \to \mathbb{C}$ be the truncated Fourier series with which Dan Gries' n-body choreography demo draws the figure-eight (definition `Fig8DemoCurve`). Then there is a figure-eight choreography of the planar equal-mass three-body problem, in the sense of `Figure8.IsFigureEight` (definition `NBodyChoreography_Figure8`), whose path stays within distance $1/100$ of the demo's curve at every time: there are $x : \mathbb{R} \to \mathbb{C}$ and $T > 0$ with $x$ a figure-eight of period $T$ and
--   $$\left| x(t) - \mathrm{demoCurve}\!\left(\frac{2\pi t}{T}\right) \right| \le \frac{1}{100} \quad \text{for all } t \in \mathbb{R}.$$
--   This makes precise that the orbit whose existence is proved by Chenciner and Montgomery is the curve shown on screen (the figure-eight has diameter about $2.2$, so the error is below half a percent of its size). Numerically the maximal distance is about $0.0049$.
-- source:
--   Curve from https://dangries.com/rectangleworld/demos/nBody/ (orbit_data_min.js, "D′(3,2) - The figure-8"); figure-eight: Chenciner, A. & Montgomery, R., Annals of Math. 152 (2000) 881-901, https://arxiv.org/abs/math/0011268

import Definitions.hex_4a.hex_c4.Def_NBodyChoreography_Figure8
import Definitions.hex_f4.hex_e6.Def_Fig8DemoCurve

theorem Figure8.figure_eight_near_demo :
    ∃ (x : ℝ → ℂ) (T : ℝ), Figure8.IsFigureEight 3 x T ∧
    ∀ t : ℝ, ‖x t - Figure8.demoCurve (2 * Real.pi * t / T)‖ ≤ 1 / 100 := by sorry
