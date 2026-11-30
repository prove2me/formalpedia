-- Prove2me | Theorems.hex_7e.hex_ee.Thm_BookProof_QgFourierElim_elimTorsion_eq_gaugeReduce
-- name    : BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-02T02:09:52.607543+00:00
-- url     : https://prove2.me/theorems/7eeea4e5-12e2-41b6-b385-c89c9fc1594b
-- title:
--   `BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce` (k : Mom) (mu nu i : Fin 3) (x : CMode) : elimTorsion k mu nu i x = gaugeReduce (extTorsionCoef k mu nu i) x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgFourierElimination`.
--
--   `BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce` (k : Mom) (mu nu i : Fin 3) (x : CMode) : elimTorsion k mu nu i x = gaugeReduce (extTorsionCoef k mu nu i) x
--
--   Formalization note: Lean 4 identifier `BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce`.

-- Generated from ChapterQgFourierElimination.lean — theorem BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
import Definitions.hex_23.hex_64.Def_ChapterQgBrstDerivativeGaugeV2



open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL
open BookProof.QgBrstDerivativeGauge

noncomputable section

theorem BookProof.QgFourierElim.elimTorsion_eq_gaugeReduce (k : Mom) (mu nu i : Fin 3) (x : CMode) :
    elimTorsion k mu nu i x = gaugeReduce (extTorsionCoef k mu nu i) x := by sorry
