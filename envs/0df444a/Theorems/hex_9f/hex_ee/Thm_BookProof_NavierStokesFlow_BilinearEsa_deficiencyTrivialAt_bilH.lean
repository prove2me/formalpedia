-- Prove2me | Theorems.hex_9f.hex_ee.Thm_BookProof_NavierStokesFlow_BilinearEsa_deficiencyTrivialAt_bilH
-- name    : BookProof.NavierStokesFlow.BilinearEsa.deficiencyTrivialAt_bilH
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:58:08.947717+00:00
-- url     : https://prove2.me/theorems/9feebb00-cd32-455e-99a0-4c2ccc42d4a5
-- title:
--   `BookProof.NavierStokesFlow.BilinearEsa.deficiencyTrivialAt_bilH` (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) (z : ℂ) (hblk : ∀ j, DeficiencyTrivialAt (lpFiniteModes ℕ) ((nsH (κ j) (hκ j)).com
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesBilinearEsa`.
--
--   `BookProof.NavierStokesFlow.BilinearEsa.deficiencyTrivialAt_bilH` (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) (z : ℂ) (hblk : ∀ j, DeficiencyTrivialAt (lpFiniteModes ℕ) ((nsH (κ j) (hκ j)).comp (Submodule.inclusion (finiteModes_le_maxDom (oscSymbol (κ j))))) z) : DeficiencyTrivialAt (lpFiniteModes (ℕ × J)) (bilH κ) z
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.BilinearEsa.deficiencyTrivialAt_bilH`.

-- Generated from ChapterNavierStokesBilinearEsa.lean — theorem BookProof.NavierStokesFlow.BilinearEsa.deficiencyTrivialAt_bilH
import Mathlib
import Definitions.hex_3d.hex_01.Def_ChapterNavierStokesBilinearEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.BilinearEsa


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine

variable {J : Type*}

theorem BookProof.NavierStokesFlow.BilinearEsa.deficiencyTrivialAt_bilH (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) (z : ℂ)
    (hblk : ∀ j, DeficiencyTrivialAt (lpFiniteModes ℕ)
      ((nsH (κ j) (hκ j)).comp
        (Submodule.inclusion (finiteModes_le_maxDom (oscSymbol (κ j))))) z) :
    DeficiencyTrivialAt (lpFiniteModes (ℕ × J)) (bilH κ) z := by sorry
