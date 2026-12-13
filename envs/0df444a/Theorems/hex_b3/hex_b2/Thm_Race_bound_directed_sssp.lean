-- Prove2me | Theorems.hex_b3.hex_b2.Thm_Race_bound_directed_sssp
-- name    : Race.bound_directed_sssp
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T19:34:02.042416+00:00
-- url     : https://prove2.me/theorems/b3b2f110-0115-544d-a7f8-149febdc3923
-- title:
--   Directed SSSP: n log^6 threshold with n log^7 time
-- statement:
--   Directed shortest paths: one uniform word-RAM program is exact on every graph, runs in C*n*(log n)^7 on graphs with at most n*floor(log2 n)^6 edges and n>=16 vertices, and within C*(n+1)*(m+1) on every graph. mvp593/math directed-sssp.
-- source:
--   mvp593/math directed-sssp (Apache-2.0). Retargeted to Lean v4.33.1/Mathlib 0df444a (ENNReal import fix, dif_pos fix, unused st_simp macro removed). Frontier cost-model/spec modules from the pinned c-hd-proof formalization.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_aa.hex_2e.Def_TSubmissionDijkstraRow
set_option autoImplicit false

theorem Race.bound_directed_sssp :
    BigOSpeedrun.DirectedSSSP.Bound ((1 : ℚ) / 1) ((6 : ℚ) / 1) ((1 : ℚ) / 1) ((7 : ℚ) / 1)
      ((0 : ℚ) / 1) := by sorry
