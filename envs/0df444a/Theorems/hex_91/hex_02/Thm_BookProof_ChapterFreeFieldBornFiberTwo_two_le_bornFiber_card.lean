-- Prove2me | Theorems.hex_91.hex_02.Thm_BookProof_ChapterFreeFieldBornFiberTwo_two_le_bornFiber_card
-- name    : BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:28:25.959985+00:00
-- url     : https://prove2.me/theorems/9102d024-b86b-4da2-8631-ab9e2ca1a564
-- title:
--   `BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card` {p : ↥(stdSimplex ℝ (Fin n))} : 2 ≤ Nat.card ↥(bornMapSphere n ⁻¹' {p})
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberTwo`.
--
--   `BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card` {p : ↥(stdSimplex ℝ (Fin n))} : 2 ≤ Nat.card ↥(bornMapSphere n ⁻¹' {p})
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card`.

-- Generated from ChapterFreeFieldBornFiberTwo.lean — theorem BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Definitions.hex_46.hex_cb.Def_ChapterFreeFieldBornCont
import Definitions.hex_e5.hex_ba.Def_ChapterFreeFieldBornQuotient
import Definitions.hex_da.hex_56.Def_ChapterFreeFieldBornFiberCardGeneral
import Mathlib
import Definitions.hex_37.hex_b0.Def_ChapterFreeFieldBornFiberTwo
open BookProof.ChapterFreeFieldBornFiberTwo


open MeasureTheory
open BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSurj
open BookProof.ChapterFreeFieldBornCont BookProof.ChapterFreeFieldBornQuotient
open BookProof.ChapterFreeFieldBornFiberCardGeneral


variable {n : ℕ}

theorem BookProof.ChapterFreeFieldBornFiberTwo.two_le_bornFiber_card {p : ↥(stdSimplex ℝ (Fin n))} :
    2 ≤ Nat.card ↥(bornMapSphere n ⁻¹' {p}) := by sorry
