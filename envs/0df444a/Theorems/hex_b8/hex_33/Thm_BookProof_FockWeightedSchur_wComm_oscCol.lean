-- Prove2me | Theorems.hex_b8.hex_33.Thm_BookProof_FockWeightedSchur_wComm_oscCol
-- name    : BookProof.FockWeightedSchur.wComm_oscCol
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T09:33:08.652687+00:00
-- url     : https://prove2.me/theorems/b833b10d-d4b9-4dce-b32f-a62a30f1b1f4
-- title:
--   `BookProof.FockWeightedSchur.wComm_oscCol` : WCommBound oscW oscCol 4
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockWeightedSchurEsa`.
--
--   `BookProof.FockWeightedSchur.wComm_oscCol` : WCommBound oscW oscCol 4
--
--   Formalization note: Lean 4 identifier `BookProof.FockWeightedSchur.wComm_oscCol`.

-- Generated from ChapterFockWeightedSchurEsa.lean — theorem BookProof.FockWeightedSchur.wComm_oscCol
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

theorem BookProof.FockWeightedSchur.wComm_oscCol : WCommBound oscW oscCol 4 := by sorry
