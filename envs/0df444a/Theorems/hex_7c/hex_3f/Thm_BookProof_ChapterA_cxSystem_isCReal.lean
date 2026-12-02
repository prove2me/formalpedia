-- Prove2me | Theorems.hex_7c.hex_3f.Thm_BookProof_ChapterA_cxSystem_isCReal
-- name    : BookProof.ChapterA.cxSystem_isCReal
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-02T13:31:55.856032+00:00
-- url     : https://prove2.me/theorems/7c3f852e-9660-44f3-a529-e4d2e6fbd052
-- title:
--   `BookProof.ChapterA.cxSystem_isCReal` (M : System ℝ W) : IsCReal (cxSystem M)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA1c`.
--
--   `BookProof.ChapterA.cxSystem_isCReal` (M : System ℝ W) : IsCReal (cxSystem M)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA.cxSystem_isCReal`.

-- Generated from ChapterA1c.lean — theorem BookProof.ChapterA.cxSystem_isCReal
import Mathlib
import Definitions.hex_82.hex_d7.Def_ChapterA1c
import Definitions.hex_79.hex_42.Def_ChapterA
import Definitions.hex_3e.hex_64.Def_ChapterA1
import Definitions.hex_99.hex_bf.Def_Complexification
open BookProof.ChapterA
open BookProof.ChapterA
open BookProof.ChapterA.AntiUnitary


open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace
open BookProof.Complexification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem BookProof.ChapterA.cxSystem_isCReal (M : System ℝ W) : IsCReal (cxSystem M) := by sorry
