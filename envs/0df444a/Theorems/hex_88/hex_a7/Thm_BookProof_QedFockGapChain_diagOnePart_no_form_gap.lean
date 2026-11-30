-- Prove2me | Theorems.hex_88.hex_a7.Thm_BookProof_QedFockGapChain_diagOnePart_no_form_gap
-- name    : BookProof.QedFockGapChain.diagOnePart_no_form_gap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:52:05.606201+00:00
-- url     : https://prove2.me/theorems/88a790e5-1a33-4309-96b1-2ffb6a9b7038
-- title:
--   `BookProof.QedFockGapChain.diagOnePart_no_form_gap` (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ} {k : ℕ} (hk : w k < m) : ∃ x : finiteModeDomain b, (x : F) ≠ 0 ∧ quadForm ((finiteM
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQedFockGapChain`.
--
--   `BookProof.QedFockGapChain.diagOnePart_no_form_gap` (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ} {k : ℕ} (hk : w k < m) : ∃ x : finiteModeDomain b, (x : F) ≠ 0 ∧ quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) x < m * ‖(x : F)‖ ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.QedFockGapChain.diagOnePart_no_form_gap`.

-- Generated from ChapterQedFockGapChain.lean — theorem BookProof.QedFockGapChain.diagOnePart_no_form_gap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_50.hex_87.Def_ChapterQedFockGapChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
open BookProof.HermiteGalerkin


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FarisLavine
open BookProof.HermiteGalerkin BookProof.HermiteCore
open BookProof.YangMillsFriedrichs
open MeasureTheory
open BookProof.FockDiagonalGapChain


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.QedFockGapChain.diagOnePart_no_form_gap (b : HilbertBasis ℕ ℂ F) (w : ℕ → ℝ) {m : ℝ} {k : ℕ}
    (hk : w k < m) :
    ∃ x : finiteModeDomain b, (x : F) ≠ 0 ∧
      quadForm ((finiteModeDomain b).subtype.comp (diagOnePart b w)) x
        < m * ‖(x : F)‖ ^ 2 := by sorry
