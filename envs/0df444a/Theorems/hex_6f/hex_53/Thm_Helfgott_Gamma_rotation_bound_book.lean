-- Prove2me | Theorems.hex_6f.hex_53.Thm_Helfgott_Gamma_rotation_bound_book
-- name    : Helfgott.Gamma_rotation_bound_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T12:04:03.215085+00:00
-- url     : https://prove2.me/theorems/6f530444-9fc3-52fb-ba66-87ad8aa96494
-- title:
--   Rotation bound for $\Gamma$, and the constants $\Gamma\le40320$, $\cos^{-a}\varphi_t\le(1.25(|t|+1))^a$, $|\sin z|\le1.18|z|e^{|\Im z|}$
-- statement:
--   Four facts: (1) for $\Re a>0$ and $0\le\varphi<\pi/2$, $|\Gamma(a)|\le e^{-\varphi|\Im a|}\Gamma(\Re a)/\cos^{\Re a}\varphi$, via the rotated Gaussian Mellin integral; (2) $\Gamma(x)\le40320$ for $3/4\le x\le9$ by convexity; (3) with $\varphi_t=\pi/2-1/(|t|+1)$, $\cos^{-a}\varphi_t\le(1.25(|t|+1))^a$ for $a\ge0$; (4) $|\sin z|\le1.18|z|e^{|\Im z|}$.
-- source:
--   TernaryGoldbach.Explicit.GammaBounds.norm_Gamma_le_rot

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace Helfgott

theorem Gamma_rotation_bound_book :
    (∀ {a : ℂ} (ha : 0 < a.re) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < π / 2),
      ‖Complex.Gamma a‖ ≤ Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re)) ∧
    (∀ {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9), Real.Gamma x ≤ 40320) ∧
    (∀ (t : ℝ) {a : ℝ} (ha : 0 ≤ a),
      (Real.cos (π / 2 - 1 / (|t| + 1))) ^ (-a) ≤ (1.25 * (|t| + 1)) ^ a) ∧
    (∀ z : ℂ, ‖Complex.sin z‖ ≤ 1.18 * ‖z‖ * Real.exp |z.im|)  := by sorry

end Helfgott
