-- Prove2me | Theorems.hex_95.hex_d5.Thm_BookProof_ScalaronHermiteEsa_GaussExpDecay_aestronglyMeasurable
-- name    : BookProof.ScalaronHermiteEsa.GaussExpDecay.aestronglyMeasurable
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:41:17.720978+00:00
-- url     : https://prove2.me/theorems/95d55262-f42f-49ea-a662-80942e04f4a3
-- title:
--   `BookProof.ScalaronHermiteEsa.GaussExpDecay.aestronglyMeasurable` {u : Vd d → ℂ} (hu : GaussExpDecay u) : AEStronglyMeasurable u (volume : Measure (Vd d))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.GaussExpDecay.aestronglyMeasurable` {u : Vd d → ℂ} (hu : GaussExpDecay u) : AEStronglyMeasurable u (volume : Measure (Vd d))
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.GaussExpDecay.aestronglyMeasurable`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.GaussExpDecay.aestronglyMeasurable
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

theorem BookProof.ScalaronHermiteEsa.GaussExpDecay.aestronglyMeasurable {u : Vd d → ℂ} (hu : GaussExpDecay u) :
    AEStronglyMeasurable u (volume : Measure (Vd d)) := by sorry
