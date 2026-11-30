-- Prove2me | Theorems.hex_81.hex_fd.Thm_BookProof_ScalaronFiberFL_WallPot_sq_div_four_le_pot
-- name    : BookProof.ScalaronFiberFL.WallPot.sq_div_four_le_pot
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T04:37:09.357692+00:00
-- url     : https://prove2.me/theorems/81fd268e-ce37-42d9-b60e-2870a6ef3e22
-- title:
--   The Lean 4 theorem `sq_div_four_le_pot` in the `ChapterScalaronFiberFL` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `sq_div_four_le_pot` in the `ChapterScalaronFiberFL` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterScalaronFiberFL.lean

-- Generated from ChapterScalaronFiberFL.lean — theorem BookProof.ScalaronFiberFL.WallPot.sq_div_four_le_pot
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_cf.hex_01.Def_ChapterSchrodingerCutoffEsa
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
open BookProof.ScalaronFiberFL
open BookProof.ScalaronFiberFL.WallPot



open MeasureTheory SchwartzMap
open BookProof.StrichartzWave
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallEsaSemibounded BookProof.WallEsaBddBelow
open BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.SchrodingerCutoff BookProof.FriedrichsExtension

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (W : WallPot) (s : ℝ)

theorem BookProof.ScalaronFiberFL.WallPot.sq_div_four_le_pot (hs : 0 ≤ s) (x : ℝ) : x ^ 2 / 4 ≤ W.pot s x := by sorry
