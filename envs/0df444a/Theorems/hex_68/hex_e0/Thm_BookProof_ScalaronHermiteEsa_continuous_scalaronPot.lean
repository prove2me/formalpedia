-- Prove2me | Theorems.hex_68.hex_e0.Thm_BookProof_ScalaronHermiteEsa_continuous_scalaronPot
-- name    : BookProof.ScalaronHermiteEsa.continuous_scalaronPot
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T10:15:21.217784+00:00
-- url     : https://prove2.me/theorems/68e04e5e-379d-430f-9aa9-0b3998e1366b
-- title:
--   `BookProof.ScalaronHermiteEsa.continuous_scalaronPot` (M alpha : ℝ) : Continuous (scalaronPot M alpha)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.continuous_scalaronPot` (M alpha : ℝ) : Continuous (scalaronPot M alpha)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.continuous_scalaronPot`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.continuous_scalaronPot
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
open BookProof.HermiteProductCore
open BookProof.Starobinsky
open BookProof.ScalaronHermiteEsa



open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ScalaronHermiteEsa.continuous_scalaronPot (M alpha : ℝ) : Continuous (scalaronPot M alpha) := by sorry
