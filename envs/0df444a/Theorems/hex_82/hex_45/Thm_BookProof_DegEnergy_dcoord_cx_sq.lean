-- Prove2me | Theorems.hex_82.hex_45.Thm_BookProof_DegEnergy_dcoord_cx_sq
-- name    : BookProof.DegEnergy.dcoord_cx_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T09:20:42.968593+00:00
-- url     : https://prove2.me/theorems/824507c2-5ca2-444e-9f21-fda890514958
-- title:
--   `BookProof.DegEnergy.dcoord_cx_sq` {χ : Vd d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (j : Fin d) (x : Vd d) : dcoord j (fun y => cx χ y ^ 2) x = 2 * cx χ x * dcoord j (cx
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDegEnergyEstimate`.
--
--   `BookProof.DegEnergy.dcoord_cx_sq` {χ : Vd d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (j : Fin d) (x : Vd d) : dcoord j (fun y => cx χ y ^ 2) x = 2 * cx χ x * dcoord j (cx χ) x
--
--   Formalization note: Lean 4 identifier `BookProof.DegEnergy.dcoord_cx_sq`.

-- Generated from ChapterDegEnergyEstimate.lean — theorem BookProof.DegEnergy.dcoord_cx_sq
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Mathlib
import Definitions.hex_89.hex_eb.Def_ChapterDegEnergyEstimate
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
open BookProof.HermiteProductCore
open BookProof.DegEnergy



open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger
open BookProof.ConvolutionCalc

noncomputable section

variable {d : ℕ}

variable (S : Finset (Fin d))

theorem BookProof.DegEnergy.dcoord_cx_sq {χ : Vd d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (j : Fin d)
    (x : Vd d) : dcoord j (fun y => cx χ y ^ 2) x = 2 * cx χ x * dcoord j (cx χ) x := by sorry
