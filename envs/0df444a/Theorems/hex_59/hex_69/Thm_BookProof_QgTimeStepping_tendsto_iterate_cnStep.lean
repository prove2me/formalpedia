-- Prove2me | Theorems.hex_59.hex_69.Thm_BookProof_QgTimeStepping_tendsto_iterate_cnStep
-- name    : BookProof.QgTimeStepping.tendsto_iterate_cnStep
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:34:46.124778+00:00
-- url     : https://prove2.me/theorems/5969c3a2-6de0-49c3-8c35-868194b97229
-- title:
--   `BookProof.QgTimeStepping.tendsto_iterate_cnStep` {t : ℝ} (ht : 0 < t) (v : H) : Tendsto (fun k : ℕ => (cnStep T (t / (k + 1)))^[k + 1] v) atTop (𝓝 (T.stoneU t v))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTimeStepping`.
--
--   `BookProof.QgTimeStepping.tendsto_iterate_cnStep` {t : ℝ} (ht : 0 < t) (v : H) : Tendsto (fun k : ℕ => (cnStep T (t / (k + 1)))^[k + 1] v) atTop (𝓝 (T.stoneU t v))
--
--   Formalization note: Lean 4 identifier `BookProof.QgTimeStepping.tendsto_iterate_cnStep`.

-- Generated from ChapterQgTimeStepping.lean — theorem BookProof.QgTimeStepping.tendsto_iterate_cnStep
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Mathlib
import Definitions.hex_a2.hex_b7.Def_ChapterQgTimeStepping
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
open BookProof.QgTimeStepping



open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgOuterFockCoreFL BookProof.QgTruncationResolvent

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : UnboundedSelfAdjoint H)

theorem BookProof.QgTimeStepping.tendsto_iterate_cnStep {t : ℝ} (ht : 0 < t) (v : H) :
    Tendsto (fun k : ℕ => (cnStep T (t / (k + 1)))^[k + 1] v) atTop
      (𝓝 (T.stoneU t v)) := by sorry
