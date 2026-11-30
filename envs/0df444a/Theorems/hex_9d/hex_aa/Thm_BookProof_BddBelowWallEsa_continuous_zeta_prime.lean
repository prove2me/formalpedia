-- Prove2me | Theorems.hex_9d.hex_aa.Thm_BookProof_BddBelowWallEsa_continuous_zeta_prime
-- name    : BookProof.BddBelowWallEsa.continuous_zeta_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:36:58.041353+00:00
-- url     : https://prove2.me/theorems/9daac3c0-a13c-40ad-a177-b22bfdc70216
-- title:
--   BookProof.BddBelowWallEsa.continuous_zeta'
-- statement:
--   BookProof.BddBelowWallEsa.continuous_zeta'

-- Generated from ChapterBddBelowWallEsa.lean — theorem BookProof.BddBelowWallEsa.continuous_zeta'
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
import Definitions.hex_b8.hex_3e.Def_ChapterWeakSecondDerivative
import Mathlib
import Definitions.hex_36.hex_c3.Def_ChapterBddBelowWallEsa
open BookProof.BddBelowWallEsa



open MeasureTheory Metric Filter Topology Set
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction BookProof.WeakSecondDeriv

noncomputable section

theorem BookProof.BddBelowWallEsa.continuous_zeta_prime (r : ℝ) : Continuous (zeta' r) := by sorry
