-- Prove2me | Theorems.hex_d1.hex_51.Thm_QObliqueEig_lemma_15
-- name    : QObliqueEig.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:28.292164+00:00
-- url     : https://prove2.me/theorems/d1513fb5-fb1f-5f4b-bcdf-e40cc6732508
-- title:
--   Lemma 15 — the half-plane map (z−1)²/(z+1)² preserves gaps: |f| ≤ 1 − 16δ/9 and ≥ 1 + 16δ/9 on |z| ≤ 1/2
-- statement:
--   Let $f(z)=(z-1)^2/(z+1)^2$ and $z=x+iy$. For $z\ne-1$: $|f(z)|=\frac{(x-1)^2+y^2}{(x+1)^2+y^2}=1-\frac{4x}{(x+1)^2+y^2}$ (103), so $|f(z)|<1$ for $x>0$, $|f(z)|=1$ for $x=0$, $|f(z)|>1$ for $x<0$. For $|z|\le1/2$ and $\delta\ge0$: $|f(z)|\le1-\frac{16}9\delta$ if $x\ge\delta$, and $|f(z)|\ge1+\frac{16}9\delta$ if $x\le-\delta$.
--
--   Differences from the source:
--   - reading: (103) and the trichotomy for every z = x + iy → z ≠ −1; reason: f has a pole at z = −1 (undefined there; in Lean x/0 = 0 would make the formula false at z = −1)
--   - reading: δ unconstrained in parts 1–2 → δ ≥ 0; reason: δ is the gap of (106); for δ < 0 part 1 fails: δ = −1, z = −0.4 gives |f(z)| = 1.96/0.36 ≈ 5.44 > 1 + 16/9
-- source:
--   arXiv:2609.40254v1, Lemma 15, p. 32

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Lemma 15** (Gap preservation; arXiv:2609.40254v1, p. 32), read with the pole `z = −1` of `f`
excluded from (103) and the trichotomy, and with a nonnegative gap `δ ≥ 0` in parts 1–2. For
`f(z) = (z − 1)²/(z + 1)²` and `z = x + iy`:
(103) `|f(z)| = ((x − 1)² + y²)/((x + 1)² + y²) = 1 − 4x/((x + 1)² + y²)`, so `|f(z)| < 1` for
`x > 0`, `= 1` for `x = 0`, `> 1` for `x < 0`; and for `|z| ≤ 1/2`:
1. `|f(z)| ≤ 1 − (16/9)δ` if `x ≥ δ`; 2. `|f(z)| ≥ 1 + (16/9)δ` if `x ≤ −δ`. -/
theorem lemma_15 :
    (∀ z : ℂ, z ≠ -1 →
      ‖halfPlaneMap z‖ = ((z.re - 1) ^ 2 + z.im ^ 2) / ((z.re + 1) ^ 2 + z.im ^ 2) ∧
      ‖halfPlaneMap z‖ = 1 - 4 * z.re / ((z.re + 1) ^ 2 + z.im ^ 2)) ∧
    (∀ z : ℂ, z ≠ -1 →
      (0 < z.re → ‖halfPlaneMap z‖ < 1) ∧ (z.re = 0 → ‖halfPlaneMap z‖ = 1) ∧
      (z.re < 0 → 1 < ‖halfPlaneMap z‖)) ∧
    (∀ (z : ℂ) (δ : ℝ), ‖z‖ ≤ 1 / 2 → 0 ≤ δ →
      (δ ≤ z.re → ‖halfPlaneMap z‖ ≤ 1 - 16 / 9 * δ) ∧
      (z.re ≤ -δ → 1 + 16 / 9 * δ ≤ ‖halfPlaneMap z‖)) := by sorry

end QObliqueEig
