-- Prove2me | Theorems.hex_56.hex_f0.Thm_RSGPaper_QuarticNumericCompile_build_poly
-- name    : RSGPaper.QuarticNumericCompile.build_poly
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:54:21.138409+00:00
-- url     : https://prove2.me/theorems/56f0bd3a-a768-5043-8f44-c3b6a8545451
-- title:
--   Polynomial running time of the padded quartic compiler
-- statement:
--   The executable quartic compiler runs in polynomial time in its padded encoded input. It computes the ordered steps, graph and chart records, and the automorphism generator images.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericCompile.build_poly :
OAI.MetricKMedian.Binary.Automatic.Poly RSGPaper.QuarticNumericCompile.build := by sorry
