-- Prove2me | Theorems.hex_87.hex_f4.Thm_BookProof_BddBelowWallEsa_wallHam_essentiallySelfAdjoint_of_bddBelow_prime
-- name    : BookProof.BddBelowWallEsa.wallHam_essentiallySelfAdjoint_of_bddBelow_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:15:31.166815+00:00
-- url     : https://prove2.me/theorems/87f47c83-37b6-4bac-9a0c-fa3a60678868
-- title:
--   BookProof.BddBelowWallEsa.wallHam_essentiallySelfAdjoint_of_bddBelow'
-- statement:
--   BookProof.BddBelowWallEsa.wallHam_essentiallySelfAdjoint_of_bddBelow'

-- Generated from ChapterBddBelowWallEsa.lean — theorem BookProof.BddBelowWallEsa.wallHam_essentiallySelfAdjoint_of_bddBelow'
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
import Definitions.hex_b8.hex_3e.Def_ChapterWeakSecondDerivative
import Mathlib
import Definitions.hex_36.hex_c3.Def_ChapterBddBelowWallEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
open BookProof.ScalaronEsa
open BookProof.ScalaronWallEsa
open BookProof.BddBelowWallEsa



open MeasureTheory Metric Filter Topology Set
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction BookProof.WeakSecondDeriv

noncomputable section

variable {V : ℝ → ℝ} {z : ℂ} {W W' : ℝ → ℂ}

theorem BookProof.BddBelowWallEsa.wallHam_essentiallySelfAdjoint_of_bddBelow_prime (V : ℝ → ℝ)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hVb : BddBelow (Set.range V)) :
    EssentiallySelfAdjointOn (ccDomain ℝ) (wallHam V hV) := by sorry
