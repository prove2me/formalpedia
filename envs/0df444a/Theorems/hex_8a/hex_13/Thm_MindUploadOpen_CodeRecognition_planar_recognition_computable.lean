-- Prove2me | Theorems.hex_8a.hex_13.Thm_MindUploadOpen_CodeRecognition_planar_recognition_computable
-- name    : MindUploadOpen.CodeRecognition.planar_recognition_computable
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T16:29:16.026621+00:00
-- url     : https://prove2.me/theorems/8a139222-3b7c-56e8-acce-1bbfa3999383
-- title:
--   Planar convex code recognition is decidable
-- statement:
--   Recognition of open convex codes in dimension 2 (the plane) is decidable.
-- source:
--   Bukh and Jeffs, Planar convex codes are decidable, Theorem 1(ii) and Section 6. https://arxiv.org/html/2207.06290v2 。空コード語を含む実現は代表点を含む十分大きい開球で有界化し、原著の有界集合の規約へ帰着できます。

import Mathlib
import Definitions.hex_e0.hex_59.Def_MOP_CodeRecognitionInput
import Definitions.hex_5e.hex_b0.Def_MOP_CodeRecognitionAliases

theorem MindUploadOpen.CodeRecognition.planar_recognition_computable :
    ComputablePred MindUploadOpen.CodeRecognition.PlanarInput := by
  sorry
