-- Prove2me | Theorems.hex_91.hex_d8.Thm_BookProof_FockQuadratic_norm_hopT
-- name    : BookProof.FockQuadratic.norm_hopT
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:59:36.003687+00:00
-- url     : https://prove2.me/theorems/91d8d640-3574-4b34-88db-21062d126121
-- title:
--   `BookProof.FockQuadratic.norm_hopT` (P Q : Idx ι) (x : Idx ι → ℂ) (b : Idx ι) : ‖hopT P Q x b‖ = amp P Q b * ‖x (tgt P Q b)‖ * ‖x b‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockQuadraticEsa`.
--
--   `BookProof.FockQuadratic.norm_hopT` (P Q : Idx ι) (x : Idx ι → ℂ) (b : Idx ι) : ‖hopT P Q x b‖ = amp P Q b * ‖x (tgt P Q b)‖ * ‖x b‖
--
--   Formalization note: Lean 4 identifier `BookProof.FockQuadratic.norm_hopT`.

-- Generated from ChapterFockQuadraticEsa.lean — theorem BookProof.FockQuadratic.norm_hopT
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Mathlib
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
open BookProof.ChapterA3n
open BookProof.NavierStokesFlow.HermiteFarisLavine
open BookProof.FockQuadratic

variable {ι : Type*}
variable {ω : ι → ℝ}


open scoped ENNReal


open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.LpNat BookProof.OperatorSeries

noncomputable section

theorem BookProof.FockQuadratic.norm_hopT (P Q : Idx ι) (x : Idx ι → ℂ) (b : Idx ι) :
    ‖hopT P Q x b‖ = amp P Q b * ‖x (tgt P Q b)‖ * ‖x b‖ := by sorry
