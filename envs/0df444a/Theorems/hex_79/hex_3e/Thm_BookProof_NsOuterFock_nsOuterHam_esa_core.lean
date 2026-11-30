-- Prove2me | Theorems.hex_79.hex_3e.Thm_BookProof_NsOuterFock_nsOuterHam_esa_core
-- name    : BookProof.NsOuterFock.nsOuterHam_esa_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:54:39.966306+00:00
-- url     : https://prove2.me/theorems/793e24a5-ca03-43d7-a9df-7c5eeefac21b
-- title:
--   `BookProof.NsOuterFock.nsOuterHam_esa_core` : EssentiallySelfAdjointOn (outerCore (nsFamily hB hbv hnu hlam hmu hgg).dim) (nsFamily hB hbv hnu hlam hmu hgg).outerHam
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsOuterFockFarisLavine`.
--
--   `BookProof.NsOuterFock.nsOuterHam_esa_core` : EssentiallySelfAdjointOn (outerCore (nsFamily hB hbv hnu hlam hmu hgg).dim) (nsFamily hB hbv hnu hlam hmu hgg).outerHam
--
--   Formalization note: Lean 4 identifier `BookProof.NsOuterFock.nsOuterHam_esa_core`.

-- Generated from ChapterNsOuterFockFarisLavine.lean — theorem BookProof.NsOuterFock.nsOuterHam_esa_core
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductCore



open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL
open BookProof.SqSumOuterFamily

noncomputable section

variable (bv : Fin 3 → ℝ) (nu lam mu gg : ℝ)
variable {bv nu lam mu gg}
variable {B : ℝ} (hB : 0 ≤ B) (hbv : ∀ j, |bv j| ≤ B) (hnu : |nu| ≤ B) (hlam : |lam| ≤ B)
  (hmu : |mu| ≤ B) (hgg : |gg| ≤ B)

theorem BookProof.NsOuterFock.nsOuterHam_esa_core :
    EssentiallySelfAdjointOn (outerCore (nsFamily hB hbv hnu hlam hmu hgg).dim)
      (nsFamily hB hbv hnu hlam hmu hgg).outerHam := by sorry
