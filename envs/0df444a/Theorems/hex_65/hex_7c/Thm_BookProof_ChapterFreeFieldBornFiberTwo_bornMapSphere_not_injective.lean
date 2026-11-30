-- Prove2me | Theorems.hex_65.hex_7c.Thm_BookProof_ChapterFreeFieldBornFiberTwo_bornMapSphere_not_injective
-- name    : BookProof.ChapterFreeFieldBornFiberTwo.bornMapSphere_not_injective
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:28:20.930569+00:00
-- url     : https://prove2.me/theorems/657cc246-e140-425e-9e42-74f8aee9c5c3
-- title:
--   `BookProof.ChapterFreeFieldBornFiberTwo.bornMapSphere_not_injective` (hn : 0 < n) : ¬ Function.Injective (bornMapSphere n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornFiberTwo`.
--
--   `BookProof.ChapterFreeFieldBornFiberTwo.bornMapSphere_not_injective` (hn : 0 < n) : ¬ Function.Injective (bornMapSphere n)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornFiberTwo.bornMapSphere_not_injective`.

-- Generated from ChapterFreeFieldBornFiberTwo.lean — theorem BookProof.ChapterFreeFieldBornFiberTwo.bornMapSphere_not_injective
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

theorem BookProof.ChapterFreeFieldBornFiberTwo.bornMapSphere_not_injective (hn : 0 < n) :
    ¬ Function.Injective (bornMapSphere n) := by sorry
