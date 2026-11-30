-- Prove2me | Theorems.hex_79.hex_c9.Thm_RSGPaper_QuarticNumericCompile_kernel_poly
-- name    : RSGPaper.QuarticNumericCompile.kernel_poly
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:54:22.209086+00:00
-- url     : https://prove2.me/theorems/79c94fb2-3a16-566c-9a4d-d6849f33cfe4
-- title:
--   Polynomial-time generator kernel calculation
-- statement:
--   The numeric calculation of the kernel data for generator enumeration has polynomial running time in the encoded padded input.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericCompile.kernel_poly :
OAI.MetricKMedian.Binary.Automatic.Poly RSGPaper.QuarticNumericCompile.kernel := by sorry
