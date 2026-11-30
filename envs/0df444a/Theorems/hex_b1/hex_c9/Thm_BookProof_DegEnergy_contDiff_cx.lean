-- Prove2me | Theorems.hex_b1.hex_c9.Thm_BookProof_DegEnergy_contDiff_cx
-- name    : BookProof.DegEnergy.contDiff_cx
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T09:20:01.951922+00:00
-- url     : https://prove2.me/theorems/b1c9a1d6-ec1b-4ef1-a257-cd96a7c13e94
-- title:
--   `BookProof.DegEnergy.contDiff_cx` {χ : Vd d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cx χ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDegEnergyEstimate`.
--
--   `BookProof.DegEnergy.contDiff_cx` {χ : Vd d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cx χ)
--
--   Formalization note: Lean 4 identifier `BookProof.DegEnergy.contDiff_cx`.

-- Generated from ChapterDegEnergyEstimate.lean — theorem BookProof.DegEnergy.contDiff_cx
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Mathlib
import Definitions.hex_89.hex_eb.Def_ChapterDegEnergyEstimate
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.DegEnergy



open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger
open BookProof.ConvolutionCalc

noncomputable section

variable {d : ℕ}

variable (S : Finset (Fin d))

theorem BookProof.DegEnergy.contDiff_cx {χ : Vd d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cx χ) := by sorry
