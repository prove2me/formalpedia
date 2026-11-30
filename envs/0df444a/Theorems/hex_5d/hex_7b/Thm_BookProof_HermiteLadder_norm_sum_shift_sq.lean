-- Prove2me | Theorems.hex_5d.hex_7b.Thm_BookProof_HermiteLadder_norm_sum_shift_sq
-- name    : BookProof.HermiteLadder.norm_sum_shift_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T14:46:47.311276+00:00
-- url     : https://prove2.me/theorems/5d7b5132-f899-4452-aaec-2757aee8042c
-- title:
--   `BookProof.HermiteLadder.norm_sum_shift_sq` (v : ι → E) (hv : Orthonormal ℂ v) (σ : ι → ι) (S : Finset ι) (hinj : ∀ a ∈ S, ∀ b ∈ S, σ a = σ b → a = b) (g : ι → ℂ) :...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteLadderShift`.
--
--   `BookProof.HermiteLadder.norm_sum_shift_sq` (v : ι → E) (hv : Orthonormal ℂ v) (σ : ι → ι) (S : Finset ι) (hinj : ∀ a ∈ S, ∀ b ∈ S, σ a = σ b → a = b) (g : ι → ℂ) : ‖∑ a ∈ S, g a • v (σ a)‖ ^ 2 = ∑ a ∈ S, ‖g a‖ ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteLadder.norm_sum_shift_sq`.

-- Generated from ChapterHermiteLadderShift.lean — theorem BookProof.HermiteLadder.norm_sum_shift_sq
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Mathlib
import Definitions.hex_14.hex_6e.Def_ChapterHermiteLadderShift
import Definitions.hex_c5.hex_97.Def_ChapterHermiteLadderOrder
import Definitions.hex_14.hex_6e.Def_ChapterHermiteLadderShift
open BookProof.HermiteLadder



open MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QgHermiteOscillator
open BookProof.HyperbolicQuadratic

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}

theorem BookProof.HermiteLadder.norm_sum_shift_sq (v : ι → E) (hv : Orthonormal ℂ v) (σ : ι → ι) (S : Finset ι)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, σ a = σ b → a = b) (g : ι → ℂ) :
    ‖∑ a ∈ S, g a • v (σ a)‖ ^ 2 = ∑ a ∈ S, ‖g a‖ ^ 2 := by sorry
