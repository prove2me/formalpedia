-- Prove2me | Theorems.hex_a7.hex_e6.Thm_BookProof_QgPhysicalSectorIdentity_wsum_creIdx
-- name    : BookProof.QgPhysicalSectorIdentity.wsum_creIdx
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:34:19.071353+00:00
-- url     : https://prove2.me/theorems/a7e64535-c718-4dcf-b0c2-42f66e73aae3
-- title:
--   `BookProof.QgPhysicalSectorIdentity.wsum_creIdx` (ω : ι → ℝ) (i : ι) : wsum ω (creIdx i) = ω i
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgPhysicalSectorIdentity`.
--
--   `BookProof.QgPhysicalSectorIdentity.wsum_creIdx` (ω : ι → ℝ) (i : ι) : wsum ω (creIdx i) = ω i
--
--   Formalization note: Lean 4 identifier `BookProof.QgPhysicalSectorIdentity.wsum_creIdx`.

-- Generated from ChapterQgPhysicalSectorIdentity.lean — theorem BookProof.QgPhysicalSectorIdentity.wsum_creIdx
import Definitions.hex_7d.hex_ed.Def_ChapterGaugeFixing
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Mathlib
import Definitions.hex_26.hex_16.Def_ChapterQgPhysicalSectorIdentity
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
open BookProof.ChapterA3n
open BookProof.QgPhysicalSectorIdentity



open BookProof.GaugeFixing
open BookProof.FockQuadratic
open BookProof.OperatorSeries
open BookProof.FarisLavine
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow.IkebeKato
open scoped ENNReal

variable {F : BiDegree → Type} (S : DerivativeVariableFixingSystem F)
variable {ι : Type*}

theorem BookProof.QgPhysicalSectorIdentity.wsum_creIdx (ω : ι → ℝ) (i : ι) : wsum ω (creIdx i) = ω i := by sorry
