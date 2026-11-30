-- Prove2me | Theorems.hex_95.hex_14.Thm_BookProof_ScalaronEsa_scalaronFullPotential_essentiallySelfAdjoint
-- name    : BookProof.ScalaronEsa.scalaronFullPotential_essentiallySelfAdjoint
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-03T11:33:32.096983+00:00
-- url     : https://prove2.me/theorems/95147bec-0c03-482d-8a6a-0485ba706c24
-- title:
--   The Lean 4 theorem `scalaronFullPotential_essentiallySelfAdjoint` in the `ChapterScalaronCoreEsa` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `scalaronFullPotential_essentiallySelfAdjoint` in the `ChapterScalaronCoreEsa` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterScalaronCoreEsa.lean

-- Generated from ChapterScalaronCoreEsa.lean — theorem BookProof.ScalaronEsa.scalaronFullPotential_essentiallySelfAdjoint
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Theorems.hex_04.hex_c0.Thm_BookProof_ScalaronEsa_contDiff_scalaronFullPotential
open BookProof.ScalaronEsa

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]


open Filter Topology MeasureTheory SchwartzMap


open BookProof.StrichartzWave BookProof.FarisLavine BookProof.Starobinsky
open BookProof.QuantumGravityDensitized BookProof.StoneBridge BookProof.NavierStokesFlow
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

theorem BookProof.ScalaronEsa.scalaronFullPotential_essentiallySelfAdjoint (M alpha : ℝ) (eRc ephi : E) :
    EssentiallySelfAdjointOn (ccDomain E)
      (opCc (scalaronFullPotential M alpha eRc ephi)
        (contDiff_scalaronFullPotential M alpha eRc ephi)) := by sorry
