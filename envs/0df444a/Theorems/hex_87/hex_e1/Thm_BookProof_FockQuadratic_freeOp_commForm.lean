-- Prove2me | Theorems.hex_87.hex_e1.Thm_BookProof_FockQuadratic_freeOp_commForm
-- name    : BookProof.FockQuadratic.freeOp_commForm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T21:14:33.594369+00:00
-- url     : https://prove2.me/theorems/87e1cc83-eb9e-4db3-b43d-750a824e8a1c
-- title:
--   `BookProof.FockQuadratic.freeOp_commForm` (hω : ∀ i, 0 ≤ ω i) (x : maxDom (sig ω)) : commForm (freeOp hω) (diagMax (sig ω)) x = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockQuadraticEsa`.
--
--   `BookProof.FockQuadratic.freeOp_commForm` (hω : ∀ i, 0 ≤ ω i) (x : maxDom (sig ω)) : commForm (freeOp hω) (diagMax (sig ω)) x = 0
--
--   Formalization note: Lean 4 identifier `BookProof.FockQuadratic.freeOp_commForm`.

-- Generated from ChapterFockQuadraticEsa.lean — theorem BookProof.FockQuadratic.freeOp_commForm
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Mathlib
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.ChapterA3n
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.FockQuadratic

variable {ι : Type*}
variable {ω : ι → ℝ}


open scoped ENNReal


open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.LpNat BookProof.OperatorSeries

noncomputable section

theorem BookProof.FockQuadratic.freeOp_commForm (hω : ∀ i, 0 ≤ ω i) (x : maxDom (sig ω)) :
    commForm (freeOp hω) (diagMax (sig ω)) x = 0 := by sorry
