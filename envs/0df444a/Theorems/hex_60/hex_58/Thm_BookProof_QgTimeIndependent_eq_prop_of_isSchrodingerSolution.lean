-- Prove2me | Theorems.hex_60.hex_58.Thm_BookProof_QgTimeIndependent_eq_prop_of_isSchrodingerSolution
-- name    : BookProof.QgTimeIndependent.eq_prop_of_isSchrodingerSolution
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T23:28:40.405393+00:00
-- url     : https://prove2.me/theorems/60589075-6fa0-4da2-a088-6578bc86f4ca
-- title:
--   `BookProof.QgTimeIndependent.eq_prop_of_isSchrodingerSolution` (T : UnboundedSelfAdjoint E) {y : ℝ → E} (hy : IsSchrodingerSolution T y) (t s : ℝ) : y t = prop T t s (y s)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTimeIndependentFlow`.
--
--   `BookProof.QgTimeIndependent.eq_prop_of_isSchrodingerSolution` (T : UnboundedSelfAdjoint E) {y : ℝ → E} (hy : IsSchrodingerSolution T y) (t s : ℝ) : y t = prop T t s (y s)
--
--   Formalization note: Lean 4 identifier `BookProof.QgTimeIndependent.eq_prop_of_isSchrodingerSolution`.

-- Generated from ChapterQgTimeIndependentFlow.lean — theorem BookProof.QgTimeIndependent.eq_prop_of_isSchrodingerSolution
import Mathlib
import Definitions.hex_13.hex_c7.Def_ChapterQgTimeIndependentFlowPromoted
import Definitions.hex_e3.hex_c8.Def_ChapterAbelianDiagonalCountable
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
import Definitions.hex_21.hex_57.Def_ChapterAbelianAtomicCondensation
open BookProof.ChapterAbelianDiagonalCountable
open BookProof.ChapterSirkTrotterKato
open BookProof.ChapterStoneResolvent
open BookProof.ChapterStoneResolvent
open BookProof.QgTimeIndependent



open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem BookProof.QgTimeIndependent.eq_prop_of_isSchrodingerSolution (T : UnboundedSelfAdjoint E) {y : ℝ → E}
    (hy : IsSchrodingerSolution T y) (t s : ℝ) : y t = prop T t s (y s) := by sorry
