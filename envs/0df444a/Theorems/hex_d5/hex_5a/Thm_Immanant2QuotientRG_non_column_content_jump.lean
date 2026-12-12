-- Prove2me | Theorems.hex_d5.hex_5a.Thm_Immanant2QuotientRG_non_column_content_jump
-- name    : Immanant2QuotientRG.non_column_content_jump
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:07:26.997391+00:00
-- url     : https://prove2.me/theorems/d55a093e-baf5-5143-8b5e-6a8ceec7328e
-- title:
--   Non column content jump: Theorem 12 (EXACT CONTENT JUMP FOR NON-COLUMN PARTITIONS mu != (1^w)):
-- statement:
--   Theorem 12 (EXACT CONTENT JUMP FOR NON-COLUMN PARTITIONS mu != (1^w)):
--       Moving the bottom box of (1^w) to (2, 1^{w-2}) increases C_1 by +w (not +2):
--         2 * C_1(2, 1^{w-2}) - 2 * C_1(1^w) = (-(w-1)*(w-2) + 2) - (-w*(w-1)) = 2 * w.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.non_column_content_jump` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L274-L285

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.non_column_content_jump (w : Int) :
    (-(w - 1) * (w - 2) + 2) - (-(w * (w - 1))) = 2 * w := by sorry
