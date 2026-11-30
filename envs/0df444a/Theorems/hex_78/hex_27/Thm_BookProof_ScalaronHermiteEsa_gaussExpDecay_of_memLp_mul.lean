-- Prove2me | Theorems.hex_78.hex_27.Thm_BookProof_ScalaronHermiteEsa_gaussExpDecay_of_memLp_mul
-- name    : BookProof.ScalaronHermiteEsa.gaussExpDecay_of_memLp_mul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:41:29.489728+00:00
-- url     : https://prove2.me/theorems/7827def9-d14d-4646-b3cc-d6b448be25c0
-- title:
--   `BookProof.ScalaronHermiteEsa.gaussExpDecay_of_memLp_mul` {u w : Vd d → ℂ} {C c : ℝ} (hu : AEStronglyMeasurable u (volume : Measure (Vd d))) (hw : MemLp w 2 (volume : Measure (Vd d
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.gaussExpDecay_of_memLp_mul` {u w : Vd d → ℂ} {C c : ℝ} (hu : AEStronglyMeasurable u (volume : Measure (Vd d))) (hw : MemLp w 2 (volume : Measure (Vd d))) (hbd : ∀ x, ‖u x‖ ≤ C * Real.exp (c * ‖x‖) * ‖w x‖) : GaussExpDecay u
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.gaussExpDecay_of_memLp_mul`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.gaussExpDecay_of_memLp_mul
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
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteCore
open BookProof.HermiteProductCore
open BookProof.ScalaronHermiteEsa



open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ScalaronHermiteEsa.gaussExpDecay_of_memLp_mul {u w : Vd d → ℂ} {C c : ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure (Vd d)))
    (hw : MemLp w 2 (volume : Measure (Vd d)))
    (hbd : ∀ x, ‖u x‖ ≤ C * Real.exp (c * ‖x‖) * ‖w x‖) :
    GaussExpDecay u := by sorry
