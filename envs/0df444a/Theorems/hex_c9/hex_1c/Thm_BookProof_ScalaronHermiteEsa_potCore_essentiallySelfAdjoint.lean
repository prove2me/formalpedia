-- Prove2me | Theorems.hex_c9.hex_1c.Thm_BookProof_ScalaronHermiteEsa_potCore_essentiallySelfAdjoint
-- name    : BookProof.ScalaronHermiteEsa.potCore_essentiallySelfAdjoint
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:42:37.604606+00:00
-- url     : https://prove2.me/theorems/c91c1c3a-d27d-44a0-953e-d0ac24f40d33
-- title:
--   `BookProof.ScalaronHermiteEsa.potCore_essentiallySelfAdjoint` {W : Vd d → ℝ} (hWc : Continuous W) (hWb : ExpBounded W) : EssentiallySelfAdjointOn (polyGaussCore (d := d)) (potCore
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.potCore_essentiallySelfAdjoint` {W : Vd d → ℝ} (hWc : Continuous W) (hWb : ExpBounded W) : EssentiallySelfAdjointOn (polyGaussCore (d := d)) (potCore W hWc hWb)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.potCore_essentiallySelfAdjoint`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.potCore_essentiallySelfAdjoint
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
open BookProof.HermiteProductCore
open BookProof.QgHermiteCore
open BookProof.QgHermiteOscillator
open BookProof.ScalaronHermiteEsa



open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ScalaronHermiteEsa.potCore_essentiallySelfAdjoint {W : Vd d → ℝ} (hWc : Continuous W)
    (hWb : ExpBounded W) :
    EssentiallySelfAdjointOn (polyGaussCore (d := d)) (potCore W hWc hWb) := by sorry
