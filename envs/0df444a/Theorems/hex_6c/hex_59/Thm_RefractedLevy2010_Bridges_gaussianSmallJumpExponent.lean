-- Prove2me | Theorems.hex_6c.hex_59.Thm_RefractedLevy2010_Bridges_gaussianSmallJumpExponent
-- name    : RefractedLevy2010.Bridges.gaussianSmallJumpExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:02:13.618962+00:00
-- url     : https://prove2.me/theorems/6c597acb-e8c7-5e98-bedd-79c763875ee0
-- title:
--   Compensated small negative Poisson jumps recover the Gaussian exponent
-- statement:
--   Use the complex exponential second-order expansion and the exact infinitesimal jump scaling.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Complex Asymptotics Filter
open scoped Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.gaussianSmallJumpExponent (σ ξ : ℝ) :
    Tendsto (fun n : ℕ =>
      let ε : ℂ := ((1 / ((n:ℝ)+1) : ℝ) : ℂ)
      (σ : ℂ)^2 / ε^2 *
        (Complex.exp (-(ξ : ℂ)*Complex.I*ε)-1+(ξ : ℂ)*Complex.I*ε))
      atTop (𝓝 (-((σ : ℂ)^2*(ξ : ℂ)^2)/2))  := by sorry
