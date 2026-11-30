-- Prove2me | Theorems.hex_53.hex_98.Thm_BookProof_FockQuadratic_wsum_tsub_of_le
-- name    : BookProof.FockQuadratic.wsum_tsub_of_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:48:43.030106+00:00
-- url     : https://prove2.me/theorems/539843de-9880-4ca5-8a97-649549ab296a
-- title:
--   `BookProof.FockQuadratic.wsum_tsub_of_le` {ω : ι → ℝ} {P a : Idx ι} (h : P ≤ a) : wsum ω (a - P) + wsum ω P = wsum ω a
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockQuadraticEsa`.
--
--   `BookProof.FockQuadratic.wsum_tsub_of_le` {ω : ι → ℝ} {P a : Idx ι} (h : P ≤ a) : wsum ω (a - P) + wsum ω P = wsum ω a
--
--   Formalization note: Lean 4 identifier `BookProof.FockQuadratic.wsum_tsub_of_le`.

-- Generated from ChapterFockQuadraticEsa.lean — theorem BookProof.FockQuadratic.wsum_tsub_of_le
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Mathlib
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
open BookProof.ChapterA3n
open BookProof.FockQuadratic

variable {ι : Type*}


open scoped ENNReal


open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.LpNat BookProof.OperatorSeries

noncomputable section

theorem BookProof.FockQuadratic.wsum_tsub_of_le {ω : ι → ℝ} {P a : Idx ι} (h : P ≤ a) :
    wsum ω (a - P) + wsum ω P = wsum ω a := by sorry
