-- Prove2me | Theorems.hex_73.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_integrable_blockPt_fa812dea64e2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_integrable_blockPt_fa812dea64e2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:32:02.011842+00:00
-- url     : https://prove2.me/theorems/73065e98-ed29-5d39-a073-b45151df6831
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count integrable block Pt fa812dea64e2: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count integrable block Pt fa812dea64e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count integrable block Pt fa812dea64e2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count integrable block Pt fa812dea64e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L71-L77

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_integrable_blockPt_fa812dea64e2 {E : Type*} [NormedAddCommGroup E] (d : HSMBlockDatum D K ι Ω)
    {Φ : ((Σ k, ι k) → ℂ) → E} (hc : ContinuousOn Φ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})
    (hinv : ∀ (c : K → ℂ) z, (∀ k, c k ≠ 0) → Φ (fun p => c p.1 * z p) = Φ z) :
    Integrable (fun x => Φ (blockPt d x)) d.dV ∧ Integrable (fun x => Φ (conjPt (blockPt d x))) d.dV := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«integrable_blockPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_integrable_blockPt_fa812dea64e2
