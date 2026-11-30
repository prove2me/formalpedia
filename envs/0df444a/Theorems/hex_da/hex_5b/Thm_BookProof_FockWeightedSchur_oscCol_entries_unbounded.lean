-- Prove2me | Theorems.hex_da.hex_5b.Thm_BookProof_FockWeightedSchur_oscCol_entries_unbounded
-- name    : BookProof.FockWeightedSchur.oscCol_entries_unbounded
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T09:33:21.280385+00:00
-- url     : https://prove2.me/theorems/da5b7a6c-1df3-4ed4-b55d-c222cfe496bc
-- title:
--   `BookProof.FockWeightedSchur.oscCol_entries_unbounded` (C : ℝ) : ∃ k : ℕ, C ≤ ‖(oscCol k) (k + 1)‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockWeightedSchurEsa`.
--
--   `BookProof.FockWeightedSchur.oscCol_entries_unbounded` (C : ℝ) : ∃ k : ℕ, C ≤ ‖(oscCol k) (k + 1)‖
--
--   Formalization note: Lean 4 identifier `BookProof.FockWeightedSchur.oscCol_entries_unbounded`.

-- Generated from ChapterFockWeightedSchurEsa.lean — theorem BookProof.FockWeightedSchur.oscCol_entries_unbounded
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

theorem BookProof.FockWeightedSchur.oscCol_entries_unbounded (C : ℝ) : ∃ k : ℕ, C ≤ ‖(oscCol k) (k + 1)‖ := by sorry
