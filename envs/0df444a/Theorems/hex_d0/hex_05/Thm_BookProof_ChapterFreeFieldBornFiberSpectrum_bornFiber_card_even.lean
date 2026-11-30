-- Prove2me | Theorems.hex_d0.hex_05.Thm_BookProof_ChapterFreeFieldBornFiberSpectrum_bornFiber_card_even
-- name    : BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_even
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:29:35.523295+00:00
-- url     : https://prove2.me/theorems/d005d1aa-222f-4d71-a986-3f916802830c
-- title:
--   `BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_even` {p : ↥(stdSimplex ℝ (Fin n))} : 2 ∣ Nat.card ↥(bornMapSphere n ⁻¹' {p})
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberSpectrum`.
--
--   `BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_even` {p : ↥(stdSimplex ℝ (Fin n))} : 2 ∣ Nat.card ↥(bornMapSphere n ⁻¹' {p})
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_even`.

-- Generated from ChapterFreeFieldBornFiberSpectrum.lean — theorem BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_even
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_0f.hex_4e.Def_ChapterFreeFieldBornSurj
import Definitions.hex_46.hex_cb.Def_ChapterFreeFieldBornCont
import Definitions.hex_e5.hex_ba.Def_ChapterFreeFieldBornQuotient
import Definitions.hex_da.hex_56.Def_ChapterFreeFieldBornFiberCardGeneral
import Definitions.hex_37.hex_b0.Def_ChapterFreeFieldBornFiberTwo
import Definitions.hex_ac.hex_51.Def_ChapterFreeFieldBornFiberBounds
import Mathlib
import Definitions.hex_19.hex_d6.Def_ChapterFreeFieldBornFiberSpectrum
open BookProof.ChapterFreeFieldBornFiberSpectrum


open MeasureTheory
open BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSurj
open BookProof.ChapterFreeFieldBornCont BookProof.ChapterFreeFieldBornQuotient
open BookProof.ChapterFreeFieldBornFiberCardGeneral
open BookProof.ChapterFreeFieldBornFiberTwo
open BookProof.ChapterFreeFieldBornFiberBounds


variable {n : ℕ}

theorem BookProof.ChapterFreeFieldBornFiberSpectrum.bornFiber_card_even {p : ↥(stdSimplex ℝ (Fin n))} :
    2 ∣ Nat.card ↥(bornMapSphere n ⁻¹' {p}) := by sorry
