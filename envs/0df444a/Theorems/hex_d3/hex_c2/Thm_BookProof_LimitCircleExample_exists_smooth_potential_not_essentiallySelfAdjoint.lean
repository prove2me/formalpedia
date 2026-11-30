-- Prove2me | Theorems.hex_d3.hex_c2.Thm_BookProof_LimitCircleExample_exists_smooth_potential_not_essentiallySelfAdjoint
-- name    : BookProof.LimitCircleExample.exists_smooth_potential_not_essentiallySelfAdjoint
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T12:05:51.520516+00:00
-- url     : https://prove2.me/theorems/d3c29d06-3e4c-46ba-87b7-e852fae82639
-- title:
--   `BookProof.LimitCircleExample.exists_smooth_potential_not_essentiallySelfAdjoint` : ∃ (V : ℝ → ℝ) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V), ¬ EssentiallySelfAdjointOn (ccDomain
-- statement:
--   Prove the following Lean 4 theorem from `ChapterLimitCircleExample`.
--
--   `BookProof.LimitCircleExample.exists_smooth_potential_not_essentiallySelfAdjoint` : ∃ (V : ℝ → ℝ) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V), ¬ EssentiallySelfAdjointOn (ccDomain ℝ) (wallHam V hV)
--
--   Formalization note: Lean 4 identifier `BookProof.LimitCircleExample.exists_smooth_potential_not_essentiallySelfAdjoint`.

-- Generated from ChapterLimitCircleExample.lean — theorem BookProof.LimitCircleExample.exists_smooth_potential_not_essentiallySelfAdjoint
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
import Mathlib
import Definitions.hex_b6.hex_c7.Def_ChapterLimitCircleExample
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
open BookProof.ScalaronEsa
open BookProof.ScalaronWallEsa
open BookProof.LimitCircleExample



open MeasureTheory Real
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction

noncomputable section

theorem BookProof.LimitCircleExample.exists_smooth_potential_not_essentiallySelfAdjoint :
    ∃ (V : ℝ → ℝ) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V),
      ¬ EssentiallySelfAdjointOn (ccDomain ℝ) (wallHam V hV) := by sorry
