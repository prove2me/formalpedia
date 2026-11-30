-- Prove2me | Theorems.hex_d3.hex_d3.Thm_BookProof_FockWeightedSchur_wdeg_eq_sum
-- name    : BookProof.FockWeightedSchur.wdeg_eq_sum
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T09:21:58.470149+00:00
-- url     : https://prove2.me/theorems/d3d30489-63a1-4c78-9868-be3023b56c93
-- title:
--   `BookProof.FockWeightedSchur.wdeg_eq_sum` {α : Conf} {S : Finset ℕ} (h : α.support ⊆ S) : wdeg w α = ∑ k ∈ S, w k ^ 2 * α k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockWeightedSchurEsa`.
--
--   `BookProof.FockWeightedSchur.wdeg_eq_sum` {α : Conf} {S : Finset ℕ} (h : α.support ⊆ S) : wdeg w α = ∑ k ∈ S, w k ^ 2 * α k
--
--   Formalization note: Lean 4 identifier `BookProof.FockWeightedSchur.wdeg_eq_sum`.

-- Generated from ChapterFockWeightedSchurEsa.lean — theorem BookProof.FockWeightedSchur.wdeg_eq_sum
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

theorem BookProof.FockWeightedSchur.wdeg_eq_sum {α : Conf} {S : Finset ℕ} (h : α.support ⊆ S) :
    wdeg w α = ∑ k ∈ S, w k ^ 2 * α k := by sorry
