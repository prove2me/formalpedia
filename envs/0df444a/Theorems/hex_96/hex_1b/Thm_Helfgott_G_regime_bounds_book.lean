-- Prove2me | Theorems.hex_96.hex_1b.Thm_Helfgott_G_regime_bounds_book
-- name    : Helfgott.G_regime_bounds_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T12:13:08.534117+00:00
-- url     : https://prove2.me/theorems/961b048b-091f-57f8-96c4-d2e19eac7ad9
-- title:
--   The two decay regimes of the twisted Gaussian Mellin transform ([H, Cor 8.0.2])
-- statement:
--   For $-1\le\Re s\le1$: (B) if $|\Im s|\ge50$ and $|\Im s|\ge\tfrac32(\pi\delta)^2$, then $|G_\delta(s)|\le0.892|\Im s|e^{-0.1598|\Im s|}$; (A) if $10\pi|\delta|\le|\Im s|<\tfrac32(\pi\delta)^2$, then with $y=|\Im s|/(\pi|\delta|)$, $|G_\delta(s)|\le0.588y^2e^{-0.1065y^2}$. Both follow from the closed rotation bound by completing the square and choosing $\theta=0.28$ (B) or $\theta=0.1866|\Im s|/(\pi\delta)^2$ (A).
-- source:
--   TernaryGoldbach.Explicit.MellinRotate.norm_G_le_regimeB

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace Helfgott

theorem G_regime_bounds_book :
    (∀ (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) (hτ : 50 ≤ |s.im|)
      (hδ : 3 / 2 * (π * δ) ^ 2 ≤ |s.im|),
      ‖Gr s δ 0‖ ≤ 0.892 * |s.im| * Real.exp (-0.1598 * |s.im|)) ∧
    (∀ (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1)
      (hy : 10 * π * |δ| ≤ |s.im|) (hm : |s.im| < 3 / 2 * (π * δ) ^ 2),
      ‖Gr s δ 0‖ ≤ 0.588 * (|s.im| / (π * |δ|)) ^ 2 *
        Real.exp (-0.1065 * (|s.im| / (π * |δ|)) ^ 2))  := by sorry

end Helfgott
