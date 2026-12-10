-- Prove2me | Theorems.hex_cd.hex_f1.Thm_mellin_rotate_book
-- name    : mellin_rotate_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T02:25:28.097182+00:00
-- url     : https://prove2.me/theorems/cdf19580-dc59-5817-baa0-74056ca911ab
-- statement:
--   $G_\delta(s)=\int_0^\infty J_r(s,\delta,0)\,dr$ 的三个基本事实：(1) $G_\delta(s)$ 是 $t^2e^{-t^2/2}e(\delta t)$ 的 Mellin 变换 $\int_0^\infty t^{s-1}\,t^2e^{-t^2/2}e(2\pi i\delta t)\,dt$；(2) 在 $\Re s\in[-1,1]$、$|\Im s|\ge 50$、$\frac32(\pi\delta)^2\le|\Im s|$ 时有 $|G_\delta(s)|\le 0.892|\Im s|e^{-0.1598|\Im s|}$；(3) 在 $10\pi|\delta|\le|\Im s|<\frac32(\pi\delta)^2$ 时有 $|G_\delta(s)|\le 0.588(\tau/(\pi|\delta|))^2e^{-0.1065(\tau/(\pi|\delta|))^2}$，$\tau=|\Im s|$。这是竖线积分估计的解析核心。

import Mathlib
import Definitions.hex_6d.hex_5d.Def_Helfgott_Explicit

open Complex MeasureTheory Set Filter Asymptotics Metric
open scoped Real Topology Interval
open Helfgott

theorem mellin_rotate_book :
    (∀ (s : ℂ) (δ : ℝ), Gr s δ 0 = ∫ t in Set.Ioi (0:ℝ), (t : ℂ) ^ (s - 1) *
      (((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t))) ∧
    (∀ (s : ℂ) (δ : ℝ), -1 ≤ s.re → s.re ≤ 1 → 50 ≤ |s.im| → 3 / 2 * (π * δ) ^ 2 ≤ |s.im| →
      ‖Gr s δ 0‖ ≤ 0.892 * |s.im| * Real.exp (-0.1598 * |s.im|)) ∧
    (∀ (s : ℂ) (δ : ℝ), -1 ≤ s.re → s.re ≤ 1 → 10 * π * |δ| ≤ |s.im| → |s.im| < 3 / 2 * (π * δ) ^ 2 →
      ‖Gr s δ 0‖ ≤ 0.588 * (|s.im| / (π * |δ|)) ^ 2 *
        Real.exp (-0.1065 * (|s.im| / (π * |δ|)) ^ 2)) := by
  sorry
