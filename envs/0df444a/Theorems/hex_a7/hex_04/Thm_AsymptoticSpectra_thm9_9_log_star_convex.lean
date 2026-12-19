-- Prove2me | Theorems.hex_a7.hex_04.Thm_AsymptoticSpectra_thm9_9_log_star_convex
-- name    : AsymptoticSpectra.thm9_9_log_star_convex
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-17T19:04:34.322478+00:00
-- url     : https://prove2.me/theorems/a7043be7-0d8e-5f3f-acc5-227309c77a22
-- title:
--   Goal — Theorem 9.9: log X_rect is star-convex w.r.t. the center triangle
-- statement:
--   Theorem 9.9 (Corollary 12.26) of Wigderson-Zuiddam: log X_rect (the coordinatewise-log of the asymptotic spectrum of rectangular matrix multiplication) is star-convex with respect to the triangle conv{(1,1,0),(1,0,1),(0,1,1)} — every point of the triangle is a star-center. Unconditional progress on Strassen's log-convexity conjecture.
-- source:
--   https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonZu_Final_Draft_Oct2023.pdf

import Mathlib
import Definitions.hex_79.hex_b6.Def_AsymptoticSpectra_Defs

namespace AsymptoticSpectra
theorem thm9_9_log_star_convex (A : RectMMSpectrum) :
    ∀ x ∈ centerTriangle, StarConvex ℝ x (logXrect A) := by sorry
end AsymptoticSpectra
