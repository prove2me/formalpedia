-- Prove2me | Theorems.hex_7d.hex_97.Thm_BookProof_QgContinuumModeInstance_starobinsky_qgContinuum_esa
-- name    : BookProof.QgContinuumModeInstance.starobinsky_qgContinuum_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:32:08.328847+00:00
-- url     : https://prove2.me/theorems/7d970b41-3db9-45e9-85f7-370f0c682939
-- title:
--   `BookProof.QgContinuumModeInstance.starobinsky_qgContinuum_esa` (M alpha : ℝ) (halpha : 0 < alpha) (g : ℝ) : EssentiallySelfAdjointOn (secN (starobinskyWall M alpha halpha) (qgCont
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgContinuumModeInstance`.
--
--   `BookProof.QgContinuumModeInstance.starobinsky_qgContinuum_esa` (M alpha : ℝ) (halpha : 0 < alpha) (g : ℝ) : EssentiallySelfAdjointOn (secN (starobinskyWall M alpha halpha) (qgContinuumModes g)).dom (secData (starobinskyWall M alpha halpha) (qgContinuumModes g)).ext
--
--   Formalization note: Lean 4 identifier `BookProof.QgContinuumModeInstance.starobinsky_qgContinuum_esa`.

-- Generated from ChapterQgContinuumModeInstance.lean — theorem BookProof.QgContinuumModeInstance.starobinsky_qgContinuum_esa
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData
open BookProof.QgContinuumModeInstance



open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

theorem BookProof.QgContinuumModeInstance.starobinsky_qgContinuum_esa (M alpha : ℝ) (halpha : 0 < alpha) (g : ℝ) :
    EssentiallySelfAdjointOn
        (secN (starobinskyWall M alpha halpha) (qgContinuumModes g)).dom
      (secData (starobinskyWall M alpha halpha) (qgContinuumModes g)).ext := by sorry
