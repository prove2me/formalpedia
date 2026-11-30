-- Prove2me | Theorems.hex_85.hex_cf.Thm_BookProof_ScalaronDensitized_densConfV_bddBelow
-- name    : BookProof.ScalaronDensitized.densConfV_bddBelow
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:21:07.332979+00:00
-- url     : https://prove2.me/theorems/85cf717b-5353-4913-864d-b9ff516b6cd2
-- title:
--   `BookProof.ScalaronDensitized.densConfV_bddBelow` {M alpha : ℝ} (halpha : 0 < alpha) : BddBelow (Set.range fun y => densConfV M alpha y)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronDensitizedTransfer`.
--
--   `BookProof.ScalaronDensitized.densConfV_bddBelow` {M alpha : ℝ} (halpha : 0 < alpha) : BddBelow (Set.range fun y => densConfV M alpha y)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronDensitized.densConfV_bddBelow`.

-- Generated from ChapterScalaronDensitizedTransfer.lean — theorem BookProof.ScalaronDensitized.densConfV_bddBelow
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

theorem BookProof.ScalaronDensitized.densConfV_bddBelow {M alpha : ℝ} (halpha : 0 < alpha) :
    BddBelow (Set.range fun y => densConfV M alpha y) := by sorry
