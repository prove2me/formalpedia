-- Prove2me | Theorems.hex_a1.hex_d7.Thm_BookProof_ScalaronDensitized_densConfV_ge
-- name    : BookProof.ScalaronDensitized.densConfV_ge
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:20:14.63156+00:00
-- url     : https://prove2.me/theorems/a1d7a855-a64e-4b86-9c95-9ccd8ae7e212
-- title:
--   `BookProof.ScalaronDensitized.densConfV_ge` {M alpha : ℝ} (halpha : 0 < alpha) (y : ℝ) : -(M ^ 4 / (16 * alpha)) ≤ densConfV M alpha y
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronDensitizedTransfer`.
--
--   `BookProof.ScalaronDensitized.densConfV_ge` {M alpha : ℝ} (halpha : 0 < alpha) (y : ℝ) : -(M ^ 4 / (16 * alpha)) ≤ densConfV M alpha y
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronDensitized.densConfV_ge`.

-- Generated from ChapterScalaronDensitizedTransfer.lean — theorem BookProof.ScalaronDensitized.densConfV_ge
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
open BookProof.ScalaronDensitized



open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

theorem BookProof.ScalaronDensitized.densConfV_ge {M alpha : ℝ} (halpha : 0 < alpha) (y : ℝ) :
    -(M ^ 4 / (16 * alpha)) ≤ densConfV M alpha y := by sorry
