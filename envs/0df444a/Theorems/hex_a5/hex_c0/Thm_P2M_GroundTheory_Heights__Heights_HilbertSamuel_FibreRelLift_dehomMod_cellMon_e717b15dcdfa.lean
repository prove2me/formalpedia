-- Prove2me | Theorems.hex_a5.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_dehomMod_cellMon_e717b15dcdfa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_dehomMod_cellMon_e717b15dcdfa
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:40.55326+00:00
-- url     : https://prove2.me/theorems/a5c05add-4262-502e-bd0f-b4fa5bae5f0c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift dehom Mod cell Mon e717b15dcdfa: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift dehom Mod cell Mon e717b15dcdfa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift dehom Mod cell Mon e717b15dcdfa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift dehom Mod cell Mon e717b15dcdfa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRelLift.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRelLift.lean#L73-L83

import Mathlib
import Definitions.hex_a9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreRelLift
import Definitions.hex_e9.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRelLift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreRelLift
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (ℓ : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_dehomMod_cellMon_e717b15dcdfa (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {I : ∀ k, Finset (ι k)} (hI : ∀ k, ∀ i ∈ I k, i = c k)
    {t : MRingOver (ZMod ℓ) ι} (ht : t ∈ KH.cellMon (ZMod ℓ) I) : dehomMod y c ℓ t = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreRelLift».«dehomMod_cellMon» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_dehomMod_cellMon_e717b15dcdfa
