-- Prove2me | Theorems.hex_b5.hex_56.Thm_MathlibGap_surjective_of_le_deriv
-- name    : MathlibGap.surjective_of_le_deriv
-- status  : Proved
-- author  : @domodus
-- created : 2026-12-05T20:24:26.00617+00:00
-- url     : https://prove2.me/theorems/b55667e6-aee4-57ea-99b1-5411bd7cf4d8
-- title:
--   A differentiable $\varphi:\mathbb{R}\to\mathbb{R}$ with $\varphi'\ge c>0$ is surjective
-- statement:
--   Let $\varphi:\mathbb{R}\to\mathbb{R}$ be differentiable with $\varphi'(t)\ge c$ for all $t$, where $c>0$. Then $\varphi$ is surjective. Indeed, by the mean value inequality
--   $$\varphi(y)-\varphi(x)\ge c\,(y-x)\qquad (x\le y),$$
--   so $\varphi(t)\to\pm\infty$ as $t\to\pm\infty$, and the intermediate value theorem gives every value.
-- source:
--   Standard; used in App. A.3 of Javanmard–Mehrabi, arXiv:2110.11950 (inverse of a generator nonlinearity with derivative bounded below)

import Mathlib

namespace MathlibGap
theorem surjective_of_le_deriv {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hφ : Differentiable ℝ φ)
    (hd : ∀ t, c ≤ deriv φ t) : Function.Surjective φ := by sorry
end MathlibGap
