-- Prove2me | Theorems.hex_7f.hex_cb.Thm_RSGPaper_eig_compiler_polytime
-- name    : RSGPaper.eig_compiler_polytime
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T02:42:46.711373+00:00
-- url     : https://prove2.me/theorems/7fcb04a4-3675-5331-ad89-a8d9cec7bcc8
-- title:
--   Polynomial running time of the graph-word reduction to EIG recognition
-- statement:
--   The deterministic graph-word compiler for Theorem 4.2 computes its reduction in polynomial time on binary words, including malformed encodings. The running-time statement uses the finite-machine model of the paper formalization.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs v2, https://hexagonmath.org/2611.01261v2, Theorem 4.2 and Appendix A.

import Definitions.hex_00.hex_45.Def_rsg_paper_eig_compiler
open RSGRecognition RSGPaper

theorem RSGPaper.eig_compiler_polytime : PolyTime wordEncoding.encode EIGRuntime.reduce := by sorry
