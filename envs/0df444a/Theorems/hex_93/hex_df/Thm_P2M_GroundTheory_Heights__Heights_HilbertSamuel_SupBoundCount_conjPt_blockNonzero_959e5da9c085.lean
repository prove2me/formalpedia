-- Prove2me | Theorems.hex_93.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_blockNonzero_959e5da9c085
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_blockNonzero_959e5da9c085
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:36:37.922063+00:00
-- url     : https://prove2.me/theorems/93df68fc-f0dc-465d-bdd0-2bafebd92538
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count conj Pt block Nonzero 959e5da9c085: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count conj Pt block Nonzero 959e5da9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count conj Pt block Nonzero 959e5da9c085 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count conj Pt block Nonzero 959e5da9c085 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L55-L58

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_blockNonzero_959e5da9c085 {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    ∀ k, ∃ i, conjPt z ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«conjPt_blockNonzero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_blockNonzero_959e5da9c085
