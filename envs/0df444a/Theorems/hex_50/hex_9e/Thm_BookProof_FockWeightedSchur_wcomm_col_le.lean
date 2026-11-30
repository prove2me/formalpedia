-- Prove2me | Theorems.hex_50.hex_9e.Thm_BookProof_FockWeightedSchur_wcomm_col_le
-- name    : BookProof.FockWeightedSchur.wcomm_col_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T09:22:59.192809+00:00
-- url     : https://prove2.me/theorems/509e688b-1c4c-4bbb-bada-891fdd5b18b3
-- title:
--   `BookProof.FockWeightedSchur.wcomm_col_le` (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col) (hB : WCommBound w col B) (j : ℕ) (L : Finset ℕ) : ∑ k ∈ L, ‖(col k) j‖ * |w j ^ 2 - w k ^ 2|
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockWeightedSchurEsa`.
--
--   `BookProof.FockWeightedSchur.wcomm_col_le` (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col) (hB : WCommBound w col B) (j : ℕ) (L : Finset ℕ) : ∑ k ∈ L, ‖(col k) j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j) ≤ B
--
--   Formalization note: Lean 4 identifier `BookProof.FockWeightedSchur.wcomm_col_le`.

-- Generated from ChapterFockWeightedSchurEsa.lean — theorem BookProof.FockWeightedSchur.wcomm_col_le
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
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.FockSecondQuantization
open BookProof.FockWeightedSchur



open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

theorem BookProof.FockWeightedSchur.wcomm_col_le (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col) (hB : WCommBound w col B)
    (j : ℕ) (L : Finset ℕ) :
    ∑ k ∈ L, ‖(col k) j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j) ≤ B := by sorry
