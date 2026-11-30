-- Prove2me | Theorems.hex_89.hex_ab.Thm_RSGPaper_SubexpTransfer_from_joint
-- name    : RSGPaper.SubexpTransfer.from_joint
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:22:41.352316+00:00
-- url     : https://prove2.me/theorems/89ab2331-61d9-5153-bda4-16537b8b49d9
-- title:
--   Fourth-root running-time transfer from graph recognition to 3-SAT
-- statement:
--   Given a joint fourth-root reduction, a recognizer on the promised graph instances whose running time has exponent proportional to the logarithm of the order to the power four minus epsilon yields a 3-SAT algorithm with exponent max of one quarter and one minus epsilon over four, for epsilon strictly between zero and four.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.SubexpTransfer.from_joint :
RSGPaper.SubexpTransfer.JointFourthRootReduction →
  ∀ (ε : ℝ),
    0 < ε →
      ε < 4 → RSGPaper.SubexpTransfer.FasterRecognition ε → RSGPaper.ThreeSATInTimeExp (Max.max (1 / 4) (1 - ε / 4)) := by sorry
