-- Prove2me | Theorems.hex_67.hex_45.Thm_BookProof_FockDiagonalGapChain_diag_fock_mass_gap
-- name    : BookProof.FockDiagonalGapChain.diag_fock_mass_gap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-30T22:43:20.393999+00:00
-- url     : https://prove2.me/theorems/6745bf31-9792-4c94-bf29-9525c69028f5
-- title:
--   `BookProof.FockDiagonalGapChain.diag_fock_mass_gap` (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ} (hm : 0 < m) (hw : ∀ k, m ≤ w k) : (∃ (Dom : Submodule ℂ Fock) (A : Dom...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockDiagonalGapChain`.
--
--   `BookProof.FockDiagonalGapChain.diag_fock_mass_gap` (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ} (hm : 0 < m) (hw : ∀ k, m ≤ w k) : (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock), IsPositiveSelfAdjointExtension (dGammaOp (opCol b (diagOnePart b w))) A) ∧ dGamma (opCol b (diagOnePart b w)) vac = 0 ∧ (∀ u : FockAlg, u 0 = 0 → m * ‖toLp u‖ ^ 2 ≤ (inner ℂ (toLp u) (toLp (dGamma (opCol b (diagOnePart b w)) u)) : ℂ).re) ∧ ∀ u : FockAlg, u 0 = 0 → u ≠ 0 → 0 < (inner ℂ (toLp u) (toLp (dGamma (opCol b (diagOnePart b w)) u)) : ℂ).re
--
--   Formalization note: Lean 4 identifier `BookProof.FockDiagonalGapChain.diag_fock_mass_gap`.

-- Generated from ChapterFockDiagonalGapChain.lean — theorem BookProof.FockDiagonalGapChain.diag_fock_mass_gap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_d3.hex_7f.Def_ChapterScalaronFockGapChain
import Mathlib
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.HermiteGalerkin
open BookProof.YangMillsFriedrichs


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockCubicQuarticStability BookProof.FockCubicUnbounded
open BookProof.FockInteractionStability
open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HermiteGalerkin
open BookProof.HermiteCore
open Module


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.FockDiagonalGapChain.diag_fock_mass_gap (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ} (hm : 0 < m)
    (hw : ∀ k, m ≤ w k) :
    (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
        IsPositiveSelfAdjointExtension (dGammaOp (opCol b (diagOnePart b w))) A) ∧
      dGamma (opCol b (diagOnePart b w)) vac = 0 ∧
      (∀ u : FockAlg, u 0 = 0 →
        m * ‖toLp u‖ ^ 2
          ≤ (inner ℂ (toLp u) (toLp (dGamma (opCol b (diagOnePart b w)) u)) : ℂ).re) ∧
      ∀ u : FockAlg, u 0 = 0 → u ≠ 0 →
        0 < (inner ℂ (toLp u) (toLp (dGamma (opCol b (diagOnePart b w)) u)) : ℂ).re := by sorry
