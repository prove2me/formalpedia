-- Prove2me | Theorems.hex_78.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_le_one_of_sup_bound_313d2bef57e3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_le_one_of_sup_bound_313d2bef57e3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:58.625599+00:00
-- url     : https://prove2.me/theorems/78f7db15-c000-5bab-988a-0f5b90675cd2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block L2 Norm le one of sup bound 313d2bef57e3: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block L2 Norm le o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block L2 Norm le one of sup bound 313d2bef57e3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count block L2 Norm le one of sup bound 313d2bef57e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L276-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L276-L299

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_le_one_of_sup_bound_313d2bef57e3 (d : HSMBlockDatum D K ι Ω) (n : ℕ) {F : MRing ι} (hF : IsMultiHomog F (blockDeg d.k₀ n))
    (h : ∀ z ∈ mcPts (mCoordIdeal d.y), ‖eval z (map (Int.castRingHom ℂ) F)‖ ≤ d.A.h z ^ n) :
    blockL2Norm d n F ≤ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«blockL2Norm_le_one_of_sup_bound» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_le_one_of_sup_bound_313d2bef57e3
