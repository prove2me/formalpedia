-- Prove2me | Theorems.hex_c5.hex_8b.Thm_BookProof_ConvolutionCalc_lapCS_reflect
-- name    : BookProof.ConvolutionCalc.lapCS_reflect
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T09:12:20.015362+00:00
-- url     : https://prove2.me/theorems/c58bc159-cb5f-45da-9937-0159e7a7d17f
-- title:
--   `BookProof.ConvolutionCalc.lapCS_reflect` {g : Vd d → ℂ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (x : Vd d) (S : Finset (Fin d)) (y : Vd d) : lapCS S (fun y => g (x - y)) y = l
-- statement:
--   Prove the following Lean 4 theorem from `ChapterConvolutionCalc`.
--
--   `BookProof.ConvolutionCalc.lapCS_reflect` {g : Vd d → ℂ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (x : Vd d) (S : Finset (Fin d)) (y : Vd d) : lapCS S (fun y => g (x - y)) y = lapCS S g (x - y)
--
--   Formalization note: Lean 4 identifier `BookProof.ConvolutionCalc.lapCS_reflect`.

-- Generated from ChapterConvolutionCalc.lean — theorem BookProof.ConvolutionCalc.lapCS_reflect
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Mathlib
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.ConvolutionCalc



open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger

noncomputable section

variable {d : ℕ}

theorem BookProof.ConvolutionCalc.lapCS_reflect {g : Vd d → ℂ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (x : Vd d)
    (S : Finset (Fin d)) (y : Vd d) :
    lapCS S (fun y => g (x - y)) y = lapCS S g (x - y) := by sorry
