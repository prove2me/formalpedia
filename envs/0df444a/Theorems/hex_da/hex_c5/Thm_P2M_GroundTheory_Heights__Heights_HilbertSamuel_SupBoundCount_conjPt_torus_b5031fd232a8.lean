-- Prove2me | Theorems.hex_da.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_torus_b5031fd232a8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_torus_b5031fd232a8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:25:02.759141+00:00
-- url     : https://prove2.me/theorems/dac58063-7c9d-5d32-a5f0-b27b880e0c87
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count conj Pt torus b5031fd232a8: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count conj Pt torus b5031fd232a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count conj Pt torus b5031fd232a8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count conj Pt torus b5031fd232a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L50-L53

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_torus_b5031fd232a8 (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    conjPt (fun p => c p.1 * z p) = fun p => starRingEnd ℂ (c p.1) * conjPt z p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«conjPt_torus» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_torus_b5031fd232a8
