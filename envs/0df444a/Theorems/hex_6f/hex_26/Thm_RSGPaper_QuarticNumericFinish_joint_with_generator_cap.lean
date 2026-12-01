-- Prove2me | Theorems.hex_6f.hex_26.Thm_RSGPaper_QuarticNumericFinish_joint_with_generator_cap
-- name    : RSGPaper.QuarticNumericFinish.joint_with_generator_cap
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T21:11:38.002354+00:00
-- url     : https://prove2.me/theorems/6f261ac2-c2c7-5394-b0e7-0c62c0fa715b
-- title:
--   Joint fourth-root reduction with at most n automorphism generators
-- statement:
--   One deterministic machine constructs the graph and supplies its chart and generating list within the fourth-root running-time bound. Its graph satisfies all the promises in Theorem 5.2, has at least two vertices, and the list is no longer than the graph order.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and its proof

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
set_option autoImplicit false
set_option maxRecDepth 8000

theorem RSGPaper.QuarticNumericFinish.joint_with_generator_cap :
RSGPaper.SubexpTransfer.JointFourthRootReductionWithGeneratorCap := by sorry
