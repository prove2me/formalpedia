-- Prove2me | Theorems.hex_d1.hex_f2.Thm_BookProof_FockQuadratic_bogoliubov_essentiallySelfAdjointOn_core
-- name    : BookProof.FockQuadratic.bogoliubov_essentiallySelfAdjointOn_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-13T05:02:00.788327+00:00
-- url     : https://prove2.me/theorems/d1f25276-1478-4bfc-8d01-0e0e53268862
-- title:
--   `BookProof.FockQuadratic.bogoliubov_essentiallySelfAdjointOn_core` (hω : ∀ i, 0 ≤ ω i) (m n : κ → ι) (g : κ → ℂ) (hsum : Summable fun k => ‖g k‖ * (ω (m k) + ω (n k) + 2)) :...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockQuadraticEsa`.
--
--   `BookProof.FockQuadratic.bogoliubov_essentiallySelfAdjointOn_core` (hω : ∀ i, 0 ≤ ω i) (m n : κ → ι) (g : κ → ℂ) (hsum : Summable fun k => ‖g k‖ * (ω (m k) + ω (n k) + 2)) : EssentiallySelfAdjointOn (lpFiniteModes (Idx ι)) ((fockH hω (fun k => pairIdx (m k) (n k)) (fun _ => (0 : Idx ι)) g (fun k => by simp) (by refine hsum.congr fun k => ?_ simp [wsum_pairIdx])).comp (Submodule.inclusion (finiteModes_le_maxDom (sig ω))))
--
--   Formalization note: Lean 4 identifier `BookProof.FockQuadratic.bogoliubov_essentiallySelfAdjointOn_core`.

-- Generated from ChapterFockQuadraticEsa.lean — theorem BookProof.FockQuadratic.bogoliubov_essentiallySelfAdjointOn_core
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Mathlib
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Theorems.hex_fc.hex_4b.Thm_BookProof_FockQuadratic_wsum_pairIdx
open BookProof.ChapterA3n
open BookProof.DirectSumEsa
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.FockQuadratic


open scoped ENNReal


open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.LpNat BookProof.OperatorSeries

noncomputable section

variable {ι : Type*}

variable {ω : ι → ℝ}
variable {κ : Type*}

theorem BookProof.FockQuadratic.bogoliubov_essentiallySelfAdjointOn_core (hω : ∀ i, 0 ≤ ω i) (m n : κ → ι) (g : κ → ℂ)
    (hsum : Summable fun k => ‖g k‖ * (ω (m k) + ω (n k) + 2)) :
    EssentiallySelfAdjointOn (lpFiniteModes (Idx ι))
      ((fockH hω (fun k => pairIdx (m k) (n k)) (fun _ => (0 : Idx ι)) g
          (fun k => by simp)
          (by
            refine hsum.congr fun k => ?_
            simp [wsum_pairIdx])).comp
        (Submodule.inclusion (finiteModes_le_maxDom (sig ω)))) := by sorry
