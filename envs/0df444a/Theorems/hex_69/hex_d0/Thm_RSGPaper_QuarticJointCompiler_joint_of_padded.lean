-- Prove2me | Theorems.hex_69.hex_d0.Thm_RSGPaper_QuarticJointCompiler_joint_of_padded
-- name    : RSGPaper.QuarticJointCompiler.joint_of_padded
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:50:34.02035+00:00
-- url     : https://prove2.me/theorems/69d017a2-b876-5819-bed1-24b55596f4d4
-- title:
--   From a polynomial-time padded compiler to a fourth-root-time machine
-- statement:
--   A polynomial-time compiler with the stipulated exact output on padded 3-SAT inputs gives one deterministic machine producing the graph, chart, and generator encodings within the fourth-root time bound. The resulting graph satisfies the promises of Theorem 5.2.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticJointCompiler.joint_of_padded :
∀ {build : RSGPaper.QuarticPaddingMachine.Accumulator → RSGRecognition.Word},
  OAI.MetricKMedian.Binary.Automatic.Poly build →
    RSGPaper.QuarticJointCompiler.Correct build → RSGPaper.SubexpTransfer.JointFourthRootReduction := by sorry
