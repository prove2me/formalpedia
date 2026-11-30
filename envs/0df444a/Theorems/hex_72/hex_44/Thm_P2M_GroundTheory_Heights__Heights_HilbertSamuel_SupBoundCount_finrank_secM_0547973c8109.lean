-- Prove2me | Theorems.hex_72.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_finrank_secM_0547973c8109
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_finrank_secM_0547973c8109
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:26.24558+00:00
-- url     : https://prove2.me/theorems/72445c90-12ab-54b3-88ad-73cb04a57e57
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count finrank sec M 0547973c8109: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count finrank sec M 0547973c8109
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count finrank sec M 0547973c8109 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count finrank sec M 0547973c8109 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L467-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L467-L472

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_finrank_secM_0547973c8109 {y : (Σ k, ι k) → Ω} {k₀ : K} {n r : ℕ} {b : Fin r → MvPolynomial (Σ k, ι k) ℚ}
    (hb : IsSecBasisM y k₀ n b) : Module.finrank ℤ (secM y (blockDeg k₀ n)) = r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«finrank_secM» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_finrank_secM_0547973c8109
