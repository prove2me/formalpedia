-- Prove2me | Theorems.hex_d1.hex_e5.Thm_TCS7167PackedSubsetSum_candidate_linear_time
-- name    : TCS7167PackedSubsetSum.candidate_linear_time
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:42:46.49801+00:00
-- url     : https://prove2.me/theorems/d1e54587-9f0d-588f-9b59-4119c63d1a7a
-- title:
--   Linear Atlas running time for the packed subset-sum candidate
-- statement:
--   A fixed deterministic Atlas tape machine computes the complete length-tagged packed subset-sum candidate on every input word of length N with clock 144(N+1).
-- source:
--   Original quantitative refinement of the Prove2Me theorem TCS7167PackedSubsetSum.candidate_fp, theorem 2410ff37-e05f-595e-aea1-a326269861ee. Machine semantics from Atlas500/GroupB/Models.lean, https://github.com/vaclavrozhon/atlas/tree/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB.

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum

theorem TCS7167PackedSubsetSum.candidate_linear_time : ∃ M : Atlas500.B.TM, ∀ w : Atlas500.B.Word, Atlas500.B.det M w (144*(w.length+1)) = some (TCS7167PackedSubsetSum.candidate w) := by sorry
