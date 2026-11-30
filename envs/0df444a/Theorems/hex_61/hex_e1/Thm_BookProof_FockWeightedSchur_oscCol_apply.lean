-- Prove2me | Theorems.hex_61.hex_e1.Thm_BookProof_FockWeightedSchur_oscCol_apply
-- name    : BookProof.FockWeightedSchur.oscCol_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T09:29:34.802985+00:00
-- url     : https://prove2.me/theorems/61e1ec02-76b7-4de5-b5a3-7bdbd44e849e
-- title:
--   `BookProof.FockWeightedSchur.oscCol_apply` (k j : ℕ) : (oscCol k) j = if j = k + 1 then ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) else if k = j + 1 then ((Real.sqrt (k : ℝ) : ℝ) : ℂ) els
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockWeightedSchurEsa`.
--
--   `BookProof.FockWeightedSchur.oscCol_apply` (k j : ℕ) : (oscCol k) j = if j = k + 1 then ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) else if k = j + 1 then ((Real.sqrt (k : ℝ) : ℝ) : ℂ) else 0
--
--   Formalization note: Lean 4 identifier `BookProof.FockWeightedSchur.oscCol_apply`.

-- Generated from ChapterFockWeightedSchurEsa.lean — theorem BookProof.FockWeightedSchur.oscCol_apply
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
open BookProof.FockWeightedSchur



open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

theorem BookProof.FockWeightedSchur.oscCol_apply (k j : ℕ) : (oscCol k) j =
    if j = k + 1 then ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ)
    else if k = j + 1 then ((Real.sqrt (k : ℝ) : ℝ) : ℂ) else 0 := by sorry
