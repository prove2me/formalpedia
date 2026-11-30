-- Prove2me | Theorems.hex_48.hex_f1.Thm_BookProof_ConvolutionCalc_dcoord_cnv
-- name    : BookProof.ConvolutionCalc.dcoord_cnv
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T09:12:57.313802+00:00
-- url     : https://prove2.me/theorems/48f1a503-2455-4786-b784-0b08aee5149d
-- title:
--   `BookProof.ConvolutionCalc.dcoord_cnv` {u ρ : Vd d → ℂ} (hu : LocallyIntegrable u (volume : Measure (Vd d))) (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterConvolutionCalc`.
--
--   `BookProof.ConvolutionCalc.dcoord_cnv` {u ρ : Vd d → ℂ} (hu : LocallyIntegrable u (volume : Measure (Vd d))) (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ) (j : Fin d) : dcoord j (cnv u ρ) = cnv u (dcoord j ρ)
--
--   Formalization note: Lean 4 identifier `BookProof.ConvolutionCalc.dcoord_cnv`.

-- Generated from ChapterConvolutionCalc.lean — theorem BookProof.ConvolutionCalc.dcoord_cnv
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Mathlib
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
open BookProof.HermiteProductCore
open BookProof.ConvolutionCalc



open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger

noncomputable section

variable {d : ℕ}

theorem BookProof.ConvolutionCalc.dcoord_cnv {u ρ : Vd d → ℂ} (hu : LocallyIntegrable u (volume : Measure (Vd d)))
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ) (j : Fin d) :
    dcoord j (cnv u ρ) = cnv u (dcoord j ρ) := by sorry
