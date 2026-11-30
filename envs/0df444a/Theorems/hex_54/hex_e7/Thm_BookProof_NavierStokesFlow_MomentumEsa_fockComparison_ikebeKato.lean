-- Prove2me | Theorems.hex_54.hex_e7.Thm_BookProof_NavierStokesFlow_MomentumEsa_fockComparison_ikebeKato
-- name    : BookProof.NavierStokesFlow.MomentumEsa.fockComparison_ikebeKato
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:21:27.084808+00:00
-- url     : https://prove2.me/theorems/54e7da5e-ba6c-40f4-87a0-75fd32bdef47
-- title:
--   `BookProof.NavierStokesFlow.MomentumEsa.fockComparison_ikebeKato` (n : ℕ → ℝ) (hn : ∀ k, 0 ≤ n k) : EssentiallySelfAdjointOn (lpFiniteModes Config) ((diagMax (fockSymbol n)).comp (
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesMomentumEsa`.
--
--   `BookProof.NavierStokesFlow.MomentumEsa.fockComparison_ikebeKato` (n : ℕ → ℝ) (hn : ∀ k, 0 ≤ n k) : EssentiallySelfAdjointOn (lpFiniteModes Config) ((diagMax (fockSymbol n)).comp (Submodule.inclusion (finiteModes_le_maxDom (fockSymbol n))))
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.MomentumEsa.fockComparison_ikebeKato`.

-- Generated from ChapterNavierStokesMomentumEsa.lean — theorem BookProof.NavierStokesFlow.MomentumEsa.fockComparison_ikebeKato
import Mathlib
import Definitions.hex_c4.hex_75.Def_ChapterNavierStokesMomentumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.MomentumEsa




open LpNat BookProof.FarisLavine IkebeKato FarisLavineLift DiagonalEsa

variable {ι : Type*}

theorem BookProof.NavierStokesFlow.MomentumEsa.fockComparison_ikebeKato (n : ℕ → ℝ) (hn : ∀ k, 0 ≤ n k) :
    EssentiallySelfAdjointOn (lpFiniteModes Config)
      ((diagMax (fockSymbol n)).comp
        (Submodule.inclusion (finiteModes_le_maxDom (fockSymbol n)))) := by sorry
