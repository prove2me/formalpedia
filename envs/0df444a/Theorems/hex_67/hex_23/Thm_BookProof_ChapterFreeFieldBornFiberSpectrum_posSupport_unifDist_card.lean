-- Prove2me | Theorems.hex_67.hex_23.Thm_BookProof_ChapterFreeFieldBornFiberSpectrum_posSupport_unifDist_card
-- name    : BookProof.ChapterFreeFieldBornFiberSpectrum.posSupport_unifDist_card
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:29:38.344332+00:00
-- url     : https://prove2.me/theorems/67239152-6070-4b4d-8517-1432e09c9e6c
-- title:
--   `BookProof.ChapterFreeFieldBornFiberSpectrum.posSupport_unifDist_card` {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : (posSupport (unifDist n k)).card = k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberSpectrum`.
--
--   `BookProof.ChapterFreeFieldBornFiberSpectrum.posSupport_unifDist_card` {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : (posSupport (unifDist n k)).card = k
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberSpectrum.posSupport_unifDist_card`.

-- Generated from ChapterFreeFieldBornFiberSpectrum.lean — theorem BookProof.ChapterFreeFieldBornFiberSpectrum.posSupport_unifDist_card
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

theorem BookProof.ChapterFreeFieldBornFiberSpectrum.posSupport_unifDist_card {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (posSupport (unifDist n k)).card = k := by sorry
