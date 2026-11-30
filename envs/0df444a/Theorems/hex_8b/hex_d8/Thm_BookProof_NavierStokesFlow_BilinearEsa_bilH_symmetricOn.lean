-- Prove2me | Theorems.hex_8b.hex_d8.Thm_BookProof_NavierStokesFlow_BilinearEsa_bilH_symmetricOn
-- name    : BookProof.NavierStokesFlow.BilinearEsa.bilH_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:58:02.640456+00:00
-- url     : https://prove2.me/theorems/8bd8d229-d1ad-4d7d-a51a-e8d134c50261
-- title:
--   `BookProof.NavierStokesFlow.BilinearEsa.bilH_symmetricOn` (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) : SymmetricOn (lpFiniteModes (ℕ × J)) (bilH κ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesBilinearEsa`.
--
--   `BookProof.NavierStokesFlow.BilinearEsa.bilH_symmetricOn` (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) : SymmetricOn (lpFiniteModes (ℕ × J)) (bilH κ)
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.BilinearEsa.bilH_symmetricOn`.

-- Generated from ChapterNavierStokesBilinearEsa.lean — theorem BookProof.NavierStokesFlow.BilinearEsa.bilH_symmetricOn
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

theorem BookProof.NavierStokesFlow.BilinearEsa.bilH_symmetricOn (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) :
    SymmetricOn (lpFiniteModes (ℕ × J)) (bilH κ) := by sorry
