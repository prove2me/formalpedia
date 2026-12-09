-- Prove2me | Theorems.hex_65.hex_87.Thm_Helfgott_memLp_fourier_book
-- name    : Helfgott.memLp_fourier_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:21:30.879603+00:00
-- url     : https://prove2.me/theorems/65877ceb-2d38-5598-9f32-f52bc220f278
-- title:
--   The Fourier transform of an $L^1\cap L^2$ function is $L^2$
-- statement:
--   If $f:\mathbb R\to\mathbb C$ is integrable and square-integrable, then $\hat f$ is square-integrable. This is obtained by identifying $\hat f$ a.e. with the $L^2$ Fourier transform of the class of $f$.
-- source:
--   TernaryGoldbach.Prelim.PlancherelReal.memLp_fourier

import Mathlib
open MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap

namespace Helfgott

theorem memLp_fourier_book {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : MemLp (𝓕 f) 2 := by sorry

end Helfgott
