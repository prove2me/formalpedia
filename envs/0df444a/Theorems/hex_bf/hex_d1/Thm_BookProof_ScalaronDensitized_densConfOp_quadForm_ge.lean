-- Prove2me | Theorems.hex_bf.hex_d1.Thm_BookProof_ScalaronDensitized_densConfOp_quadForm_ge
-- name    : BookProof.ScalaronDensitized.densConfOp_quadForm_ge
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:22:10.349298+00:00
-- url     : https://prove2.me/theorems/bfd101f2-a9b4-4707-82f9-16d14782e260
-- title:
--   `BookProof.ScalaronDensitized.densConfOp_quadForm_ge` (halpha : 0 < alpha) (f : densConfCore M alpha) : -(M ^ 4 / (16 * alpha)) * ‖(f : Lp ℂ 2 qgSrcMeasure)‖ ^ 2 ≤ quadForm ((densC
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronDensitizedTransfer`.
--
--   `BookProof.ScalaronDensitized.densConfOp_quadForm_ge` (halpha : 0 < alpha) (f : densConfCore M alpha) : -(M ^ 4 / (16 * alpha)) * ‖(f : Lp ℂ 2 qgSrcMeasure)‖ ^ 2 ≤ quadForm ((densConfCore M alpha).subtype.comp (densConfOp M alpha)) f
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronDensitized.densConfOp_quadForm_ge`.

-- Generated from ChapterScalaronDensitizedTransfer.lean — theorem BookProof.ScalaronDensitized.densConfOp_quadForm_ge
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
open BookProof.QuantumGravityHalfDensity
open BookProof.ScalaronDensitized



open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable (M alpha : ℝ)
variable {X : Type*} [MeasurableSpace X]

theorem BookProof.ScalaronDensitized.densConfOp_quadForm_ge (halpha : 0 < alpha) (f : densConfCore M alpha) :
    -(M ^ 4 / (16 * alpha)) * ‖(f : Lp ℂ 2 qgSrcMeasure)‖ ^ 2
      ≤ quadForm ((densConfCore M alpha).subtype.comp (densConfOp M alpha)) f := by sorry
