-- Prove2me | Theorems.hex_74.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_N_injective_c23cdbd1e43c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_N_injective_c23cdbd1e43c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:03.013132+00:00
-- url     : https://prove2.me/theorems/74772f42-ba43-55b3-9da1-0ddd1fca02f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum N injective c23cdbd1e43c: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum N injective c23cdbd1e43c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum N injective c23cdbd1e43c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum N injective c23cdbd1e43c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageDatum.lean#L127-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageDatum.lean#L127-L138

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_be.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]
variable {r : ℕ} {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ}
  {N : Matrix (ι k₀) (Ix (Fin r)) ℤ} {x : Ix (Fin r) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_N_injective_c23cdbd1e43c (hB : IsBlockImage y k₀ M N x) (hx : LinearIndependent ℤ x) :
    ∀ u : Ix (Fin r) → ℂ, (fun i => ∑ j, (N i j : ℂ) * u j) = 0 → u = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageDatum».«N_injective» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_N_injective_c23cdbd1e43c
