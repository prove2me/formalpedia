-- Prove2me | Theorems.hex_4d.hex_46.Thm_BookProof_NsOuterFock_nsFamily_vv
-- name    : BookProof.NsOuterFock.nsFamily_vv
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:31:05.791803+00:00
-- url     : https://prove2.me/theorems/4d46f2b9-a896-446a-972d-a0cfe49971b8
-- title:
--   `BookProof.NsOuterFock.nsFamily_vv` (n : ℕ) (r : Fin n × NsLoc) (I : Fin ((nsFamily hB hbv hnu hlam hmu hgg).dim n)) : (nsFamily hB hbv hnu hlam hmu hgg).vv n r I = nsVec bv nu lam
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsOuterFockFarisLavine`.
--
--   `BookProof.NsOuterFock.nsFamily_vv` (n : ℕ) (r : Fin n × NsLoc) (I : Fin ((nsFamily hB hbv hnu hlam hmu hgg).dim n)) : (nsFamily hB hbv hnu hlam hmu hgg).vv n r I = nsVec bv nu lam mu gg n r I
--
--   Formalization note: Lean 4 identifier `BookProof.NsOuterFock.nsFamily_vv`.

-- Generated from ChapterNsOuterFockFarisLavine.lean — theorem BookProof.NsOuterFock.nsFamily_vv
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa



open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL

noncomputable section

variable (bv : Fin 3 → ℝ) (nu lam mu gg : ℝ)
variable {bv nu lam mu gg}
variable {B : ℝ} (hB : 0 ≤ B) (hbv : ∀ j, |bv j| ≤ B) (hnu : |nu| ≤ B) (hlam : |lam| ≤ B)
  (hmu : |mu| ≤ B) (hgg : |gg| ≤ B)

theorem BookProof.NsOuterFock.nsFamily_vv (n : ℕ) (r : Fin n × NsLoc)
    (I : Fin ((nsFamily hB hbv hnu hlam hmu hgg).dim n)) :
    (nsFamily hB hbv hnu hlam hmu hgg).vv n r I = nsVec bv nu lam mu gg n r I := by sorry
