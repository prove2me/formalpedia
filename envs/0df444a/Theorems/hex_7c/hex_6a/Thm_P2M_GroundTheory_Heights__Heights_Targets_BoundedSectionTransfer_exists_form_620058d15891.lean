-- Prove2me | Theorems.hex_7c.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_exists_form_620058d15891
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_exists_form_620058d15891
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:05:57.998939+00:00
-- url     : https://prove2.me/theorems/7c6a0003-7738-5599-86ae-da25b2226594
-- title:
--   P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer exists form 620058d15891: P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer exists form 620058d15891
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer exists form 620058d15891 construction uses the P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer exists form 620058d15891 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L71-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L71-L102

import Mathlib
import Definitions.hex_0b.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_exists_form_620058d15891 {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ chartRingZ y c) :
    ∃ (δ : K → ℕ) (G : MRing ι), IsMultiHomog G δ ∧ aeval y G = x * ∏ k, y ⟨k, c k⟩ ^ δ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BoundedSectionTransfer».«exists_form» := P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_exists_form_620058d15891
