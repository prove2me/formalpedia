-- Prove2me | Theorems.hex_81.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isSmallH_iff_372ca6dc187e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isSmallH_iff_372ca6dc187e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:59.797155+00:00
-- url     : https://prove2.me/theorems/816f8905-d39e-500a-a261-589931f58f22
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Small H iff 372ca6dc187e: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Small H iff 372ca6dc187e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Small H iff 372ca6dc187e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Small H iff 372ca6dc187e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L301-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L301-L330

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isSmallH_iff_372ca6dc187e (d : HSMBlockDatum D K ι Ω) (n : ℕ) {F : MRing ι} (hF : IsMultiHomog F (blockDeg d.k₀ n)) :
    IsSmallH (mCoordIdeal d.y) d.y d.A n (aeval d.y F) ↔
      ∀ z ∈ mcPts (mCoordIdeal d.y), ‖eval z (map (Int.castRingHom ℂ) F)‖ ≤ d.A.h z ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«isSmallH_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isSmallH_iff_372ca6dc187e
