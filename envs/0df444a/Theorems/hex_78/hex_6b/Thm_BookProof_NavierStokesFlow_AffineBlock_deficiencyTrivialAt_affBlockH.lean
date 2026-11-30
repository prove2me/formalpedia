-- Prove2me | Theorems.hex_78.hex_6b.Thm_BookProof_NavierStokesFlow_AffineBlock_deficiencyTrivialAt_affBlockH
-- name    : BookProof.NavierStokesFlow.AffineBlock.deficiencyTrivialAt_affBlockH
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:57:17.334836+00:00
-- url     : https://prove2.me/theorems/786bbc67-5ea2-42b4-848f-1d0dc12c6c6e
-- title:
--   `BookProof.NavierStokesFlow.AffineBlock.deficiencyTrivialAt_affBlockH` (κ c : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) (hc : ∀ j, 0 ≤ c j) (z : ℂ) (hblk : ∀ j, DeficiencyTrivialAt (lpFiniteModes
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesAffineBlockEsa`.
--
--   `BookProof.NavierStokesFlow.AffineBlock.deficiencyTrivialAt_affBlockH` (κ c : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) (hc : ∀ j, 0 ≤ c j) (z : ℂ) (hblk : ∀ j, DeficiencyTrivialAt (lpFiniteModes ℕ) ((affH (hκ j) (hc j)).comp (Submodule.inclusion (finiteModes_le_maxDom (oscSymbol (affMu (κ j) (c j)))))) z) : DeficiencyTrivialAt (lpFiniteModes (ℕ × J)) (affBlockH κ c hκ hc) z
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.AffineBlock.deficiencyTrivialAt_affBlockH`.

-- Generated from ChapterNavierStokesAffineBlockEsa.lean — theorem BookProof.NavierStokesFlow.AffineBlock.deficiencyTrivialAt_affBlockH
import Mathlib
import Definitions.hex_17.hex_bb.Def_ChapterNavierStokesAffineBlockEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.AffineFiber.PairShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.AffineBlock


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine ShiftHamiltonian AffineFiber BilinearEsa

variable {J : Type*}

theorem BookProof.NavierStokesFlow.AffineBlock.deficiencyTrivialAt_affBlockH (κ c : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) (hc : ∀ j, 0 ≤ c j)
    (z : ℂ)
    (hblk : ∀ j, DeficiencyTrivialAt (lpFiniteModes ℕ)
      ((affH (hκ j) (hc j)).comp
        (Submodule.inclusion (finiteModes_le_maxDom (oscSymbol (affMu (κ j) (c j)))))) z) :
    DeficiencyTrivialAt (lpFiniteModes (ℕ × J)) (affBlockH κ c hκ hc) z := by sorry
