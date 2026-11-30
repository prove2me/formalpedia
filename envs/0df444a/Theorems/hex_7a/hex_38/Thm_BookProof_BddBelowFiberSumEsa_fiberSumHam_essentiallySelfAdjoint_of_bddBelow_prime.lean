-- Prove2me | Theorems.hex_7a.hex_38.Thm_BookProof_BddBelowFiberSumEsa_fiberSumHam_essentiallySelfAdjoint_of_bddBelow_prime
-- name    : BookProof.BddBelowFiberSumEsa.fiberSumHam_essentiallySelfAdjoint_of_bddBelow_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T16:27:06.955384+00:00
-- url     : https://prove2.me/theorems/7a3880ee-a934-40d9-9d97-822937192d62
-- title:
--   The Lean 4 theorem `fiberSumHam_essentiallySelfAdjoint_of_bddBelow_prime` in the `ChapterBddBelowFiberSumEsa` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `fiberSumHam_essentiallySelfAdjoint_of_bddBelow'` in the `ChapterBddBelowFiberSumEsa` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterBddBelowFiberSumEsa.lean

-- Generated from ChapterBddBelowFiberSumEsa.lean — theorem BookProof.BddBelowFiberSumEsa.fiberSumHam_essentiallySelfAdjoint_of_bddBelow'
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.BddBelowFiberSumEsa

variable {ι : Type*}



open MeasureTheory
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa

noncomputable section

theorem BookProof.BddBelowFiberSumEsa.fiberSumHam_essentiallySelfAdjoint_of_bddBelow_prime (V : ι → ℝ → ℝ)
    (hV : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (V i))
    (hbdd : ∀ i, BddBelow (Set.range (V i))) :
    EssentiallySelfAdjointOn (fiberCore ι) (fiberSumHam V hV) := by sorry
