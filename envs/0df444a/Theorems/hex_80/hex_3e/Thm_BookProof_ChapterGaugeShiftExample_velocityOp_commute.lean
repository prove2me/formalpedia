-- Prove2me | Theorems.hex_80.hex_3e.Thm_BookProof_ChapterGaugeShiftExample_velocityOp_commute
-- name    : BookProof.ChapterGaugeShiftExample.velocityOp_commute
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T11:18:02.857128+00:00
-- url     : https://prove2.me/theorems/803ee672-c607-41ec-9e52-3228885c7eb0
-- title:
--   `BookProof.ChapterGaugeShiftExample.velocityOp_commute` (v w : LinfZ) : velocityOp v * velocityOp w = velocityOp w * velocityOp v
-- statement:
--   Prove the following Lean 4 theorem from `ChapterGaugeShiftExample`.
--
--   `BookProof.ChapterGaugeShiftExample.velocityOp_commute` (v w : LinfZ) : velocityOp v * velocityOp w = velocityOp w * velocityOp v
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterGaugeShiftExample.velocityOp_commute`.

-- Generated from ChapterGaugeShiftExample.lean — theorem BookProof.ChapterGaugeShiftExample.velocityOp_commute
import Mathlib
import Definitions.hex_99.hex_db.Def_ChapterGaugeShiftExample
import Definitions.hex_f3.hex_65.Def_ChapterContinuityUnitary
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
open BookProof.ChapterContinuityUnitary
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterGaugeShiftExample


open scoped InnerProductSpace


open BookProof.ChapterContinuityUnitaryInfinite

theorem BookProof.ChapterGaugeShiftExample.velocityOp_commute (v w : LinfZ) :
    velocityOp v * velocityOp w = velocityOp w * velocityOp v := by sorry
