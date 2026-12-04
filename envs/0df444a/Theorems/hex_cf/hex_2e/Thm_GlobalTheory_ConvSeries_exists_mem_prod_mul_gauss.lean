-- Prove2me | Theorems.hex_cf.hex_2e.Thm_GlobalTheory_ConvSeries_exists_mem_prod_mul_gauss
-- name    : GlobalTheory.ConvSeries.exists_mem_prod_mul_gauss
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:55:29.58941+00:00
-- url     : https://prove2.me/theorems/cf2e74d0-9e64-511c-adf5-74d232f86c8f
-- title:
--   Conv Series: exists mem prod mul gauss
-- statement:
--   The Conv Series construction uses the exists mem prod mul gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianMulMultilinearDiagonalMemSchwartzSubmodu.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianMulMultilinearDiagonalMemSchwartzSubmodu.lean#L9-L24

import Mathlib
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowForm
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianMulMultilinearDiagonalMemSchwartzSubmodu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.ConvSeries

theorem GlobalTheory.ConvSeries.exists_mem_prod_mul_gauss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Submodule ℂ (SchwartzMap E ℂ))
    (hM : ∀ (ℓ : E →L[ℝ] ℝ) (f f₁ : SchwartzMap E ℂ), f ∈ M → (∀ x, f₁ x = (ℓ x : ℂ) * f x) → f₁ ∈ M)
    (G : SchwartzMap E ℂ) (hG : G ∈ M) :
    ∀ (m : ℕ) (ℓ : Fin m → E →L[ℝ] ℝ), ∃ t ∈ M, ∀ y, t y = (∏ i, ((ℓ i y : ℝ) : ℂ)) * G y := by sorry
