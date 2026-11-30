-- Prove2me | Theorems.hex_a1.hex_f3.Thm_BookProof_ScalaronHermiteEsa_gaussExpDecay_lp
-- name    : BookProof.ScalaronHermiteEsa.gaussExpDecay_lp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:42:17.352975+00:00
-- url     : https://prove2.me/theorems/a1f3c8fb-7f21-4217-8fe9-61a880a6604b
-- title:
--   `BookProof.ScalaronHermiteEsa.gaussExpDecay_lp` (w : L2d d) : GaussExpDecay ((w : Vd d → ℂ))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.gaussExpDecay_lp` (w : L2d d) : GaussExpDecay ((w : Vd d → ℂ))
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.gaussExpDecay_lp`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.gaussExpDecay_lp
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.ScalaronHermiteEsa



open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ScalaronHermiteEsa.gaussExpDecay_lp (w : L2d d) : GaussExpDecay ((w : Vd d → ℂ)) := by sorry
