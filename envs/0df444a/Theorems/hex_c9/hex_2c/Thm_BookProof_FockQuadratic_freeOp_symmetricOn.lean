-- Prove2me | Theorems.hex_c9.hex_2c.Thm_BookProof_FockQuadratic_freeOp_symmetricOn
-- name    : BookProof.FockQuadratic.freeOp_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T21:03:54.585995+00:00
-- url     : https://prove2.me/theorems/c92cb497-7ebd-4d86-b95f-0118206d0161
-- title:
--   `BookProof.FockQuadratic.freeOp_symmetricOn` (hω : ∀ i, 0 ≤ ω i) : SymmetricOn (maxDom (sig ω)) (freeOp hω)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockQuadraticEsa`.
--
--   `BookProof.FockQuadratic.freeOp_symmetricOn` (hω : ∀ i, 0 ≤ ω i) : SymmetricOn (maxDom (sig ω)) (freeOp hω)
--
--   Formalization note: Lean 4 identifier `BookProof.FockQuadratic.freeOp_symmetricOn`.

-- Generated from ChapterFockQuadraticEsa.lean — theorem BookProof.FockQuadratic.freeOp_symmetricOn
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

theorem BookProof.FockQuadratic.freeOp_symmetricOn (hω : ∀ i, 0 ≤ ω i) :
    SymmetricOn (maxDom (sig ω)) (freeOp hω) := by sorry
