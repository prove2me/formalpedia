-- Prove2me | Theorems.hex_cf.hex_3d.Thm_BookProof_ScalaronHermiteEsa_gaussExpDecay_mul_lp
-- name    : BookProof.ScalaronHermiteEsa.gaussExpDecay_mul_lp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:42:06.354549+00:00
-- url     : https://prove2.me/theorems/cf3d12ee-6130-42f9-9c5e-0ee4fff5cc43
-- title:
--   `BookProof.ScalaronHermiteEsa.gaussExpDecay_mul_lp` {g : Vd d → ℂ} {C c : ℝ} (hg : AEStronglyMeasurable g (volume : Measure (Vd d))) (hbd : ∀ x, ‖g x‖ ≤ C * Real.exp (c * ‖x‖)) (w
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.gaussExpDecay_mul_lp` {g : Vd d → ℂ} {C c : ℝ} (hg : AEStronglyMeasurable g (volume : Measure (Vd d))) (hbd : ∀ x, ‖g x‖ ≤ C * Real.exp (c * ‖x‖)) (w : L2d d) : GaussExpDecay (fun x : Vd d => g x * (w : Vd d → ℂ) x)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.gaussExpDecay_mul_lp`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.gaussExpDecay_mul_lp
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

theorem BookProof.ScalaronHermiteEsa.gaussExpDecay_mul_lp {g : Vd d → ℂ} {C c : ℝ}
    (hg : AEStronglyMeasurable g (volume : Measure (Vd d)))
    (hbd : ∀ x, ‖g x‖ ≤ C * Real.exp (c * ‖x‖)) (w : L2d d) :
    GaussExpDecay (fun x : Vd d => g x * (w : Vd d → ℂ) x) := by sorry
