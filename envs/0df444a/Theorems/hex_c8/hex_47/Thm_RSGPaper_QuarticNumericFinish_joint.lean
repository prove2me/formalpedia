-- Prove2me | Theorems.hex_c8.hex_47.Thm_RSGPaper_QuarticNumericFinish_joint
-- name    : RSGPaper.QuarticNumericFinish.joint
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:57:23.22299+00:00
-- url     : https://prove2.me/theorems/c8471461-1dd6-535c-8dee-8169f5128538
-- title:
--   A joint fourth-root-time graph and certificate reduction
-- statement:
--   There is a deterministic machine producing the graph, chart, and generator encodings jointly for every 3-SAT formula. Its running time has a fourth-root exponential factor in formula size and a polynomial factor in the encoded input length. The graph satisfies the promises of Theorem 5.2 and is Riemannian symmetric exactly when the input formula is satisfiable.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticNumericFinish.joint :
RSGPaper.SubexpTransfer.JointFourthRootReduction := by sorry
