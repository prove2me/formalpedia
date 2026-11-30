-- Prove2me | Theorems.hex_61.hex_2e.Thm_BookProof_FockQuadratic_hopOp_pairing
-- name    : BookProof.FockQuadratic.hopOp_pairing
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:59:17.685402+00:00
-- url     : https://prove2.me/theorems/612e5f58-51ab-4009-9514-300588b372ed
-- title:
--   `BookProof.FockQuadratic.hopOp_pairing` (hω : ∀ i, 0 ≤ ω i) {P Q : Idx ι} (hPQ : deg P + deg Q ≤ 2) (hQP : deg Q + deg P ≤ 2) (x y : maxDom (sig ω)) : (inner ℂ (hopOp hω P Q hPQ x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockQuadraticEsa`.
--
--   `BookProof.FockQuadratic.hopOp_pairing` (hω : ∀ i, 0 ≤ ω i) {P Q : Idx ι} (hPQ : deg P + deg Q ≤ 2) (hQP : deg Q + deg P ≤ 2) (x y : maxDom (sig ω)) : (inner ℂ (hopOp hω P Q hPQ x : L2I (Idx ι)) (y : L2I (Idx ι)) : ℂ) = inner ℂ (x : L2I (Idx ι)) (hopOp hω Q P hQP y : L2I (Idx ι))
--
--   Formalization note: Lean 4 identifier `BookProof.FockQuadratic.hopOp_pairing`.

-- Generated from ChapterFockQuadraticEsa.lean — theorem BookProof.FockQuadratic.hopOp_pairing
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Mathlib
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.ChapterA3n
open BookProof.NavierStokesFlow.HermiteFarisLavine
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.FockQuadratic

variable {ι : Type*}
variable {ω : ι → ℝ}


open scoped ENNReal


open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.LpNat BookProof.OperatorSeries

noncomputable section

theorem BookProof.FockQuadratic.hopOp_pairing (hω : ∀ i, 0 ≤ ω i) {P Q : Idx ι} (hPQ : deg P + deg Q ≤ 2)
    (hQP : deg Q + deg P ≤ 2) (x y : maxDom (sig ω)) :
    (inner ℂ (hopOp hω P Q hPQ x : L2I (Idx ι)) (y : L2I (Idx ι)) : ℂ)
      = inner ℂ (x : L2I (Idx ι)) (hopOp hω Q P hQP y : L2I (Idx ι)) := by sorry
