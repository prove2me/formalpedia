-- Prove2me | Theorems.hex_c2.hex_56.Thm_BookProof_ScalaronDensitized_halfDensityUnitary_densConfCore_surjective
-- name    : BookProof.ScalaronDensitized.halfDensityUnitary_densConfCore_surjective
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:21:16.068418+00:00
-- url     : https://prove2.me/theorems/c256322a-d8fe-4a5e-87de-f8555298c61a
-- title:
--   `BookProof.ScalaronDensitized.halfDensityUnitary_densConfCore_surjective` (h : densConfCore M alpha) : ∃ x : physConfCore M alpha, halfDensityUnitary (x : Lp ℂ 2 physMeasure) = (h
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronDensitizedTransfer`.
--
--   `BookProof.ScalaronDensitized.halfDensityUnitary_densConfCore_surjective` (h : densConfCore M alpha) : ∃ x : physConfCore M alpha, halfDensityUnitary (x : Lp ℂ 2 physMeasure) = (h : Lp ℂ 2 qgSrcMeasure)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronDensitized.halfDensityUnitary_densConfCore_surjective`.

-- Generated from ChapterScalaronDensitizedTransfer.lean — theorem BookProof.ScalaronDensitized.halfDensityUnitary_densConfCore_surjective
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_7a.hex_00.Def_ChapterScalaronDensitizedTransfer
import Definitions.hex_75.hex_7a.Def_ChapterQuantumGravityHalfDensity
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
open BookProof.QuantumGravityHalfDensity
open BookProof.Starobinsky
open BookProof.ScalaronDensitized



open MeasureTheory Set Filter Topology
open BookProof.Starobinsky BookProof.QuantumGravityDensitized
open BookProof.QuantumGravityHalfDensity
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.FockContinuum
open BookProof.FarisLavine BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

variable (M alpha : ℝ)

theorem BookProof.ScalaronDensitized.halfDensityUnitary_densConfCore_surjective (h : densConfCore M alpha) :
    ∃ x : physConfCore M alpha,
      halfDensityUnitary (x : Lp ℂ 2 physMeasure) = (h : Lp ℂ 2 qgSrcMeasure) := by sorry
