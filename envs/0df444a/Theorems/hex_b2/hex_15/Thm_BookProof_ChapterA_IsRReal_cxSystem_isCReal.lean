-- Prove2me | Theorems.hex_b2.hex_15.Thm_BookProof_ChapterA_IsRReal_cxSystem_isCReal
-- name    : BookProof.ChapterA.IsRReal.cxSystem_isCReal
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-02T13:31:55.552209+00:00
-- url     : https://prove2.me/theorems/b2158837-44b1-4b79-8121-7a75e45a141a
-- title:
--   `BookProof.ChapterA.IsRReal.cxSystem_isCReal` {M : System ℝ W} (_ : IsRReal M) : IsCReal (cxSystem M)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA1c`.
--
--   `BookProof.ChapterA.IsRReal.cxSystem_isCReal` {M : System ℝ W} (_ : IsRReal M) : IsCReal (cxSystem M)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA.IsRReal.cxSystem_isCReal`.

-- Generated from ChapterA1c.lean — theorem BookProof.ChapterA.IsRReal.cxSystem_isCReal
import Mathlib
import Definitions.hex_82.hex_d7.Def_ChapterA1c
import Definitions.hex_79.hex_42.Def_ChapterA
import Definitions.hex_99.hex_bf.Def_Complexification
open BookProof.ChapterA
open BookProof.ChapterA


open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace
open BookProof.Complexification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem BookProof.ChapterA.IsRReal.cxSystem_isCReal {M : System ℝ W} (_ : IsRReal M) :
    IsCReal (cxSystem M) := by sorry
