-- Prove2me | Theorems.hex_4e.hex_8e.Thm_BookProof_FockQuadratic_sig_tgt
-- name    : BookProof.FockQuadratic.sig_tgt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:57:26.205816+00:00
-- url     : https://prove2.me/theorems/4e8e9fba-f336-4a53-b786-c71799653323
-- title:
--   `BookProof.FockQuadratic.sig_tgt` {ω : ι → ℝ} {P Q a : Idx ι} (h : P ≤ a) : sig ω (tgt P Q a) = sig ω a - wsum ω P - deg P + wsum ω Q + deg Q
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockQuadraticEsa`.
--
--   `BookProof.FockQuadratic.sig_tgt` {ω : ι → ℝ} {P Q a : Idx ι} (h : P ≤ a) : sig ω (tgt P Q a) = sig ω a - wsum ω P - deg P + wsum ω Q + deg Q
--
--   Formalization note: Lean 4 identifier `BookProof.FockQuadratic.sig_tgt`.

-- Generated from ChapterFockQuadraticEsa.lean — theorem BookProof.FockQuadratic.sig_tgt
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

theorem BookProof.FockQuadratic.sig_tgt {ω : ι → ℝ} {P Q a : Idx ι} (h : P ≤ a) :
    sig ω (tgt P Q a) = sig ω a - wsum ω P - deg P + wsum ω Q + deg Q := by sorry
