-- Prove2me | Theorems.hex_a6.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_mem_chartRingZ_0eec368223fc
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_mem_chartRingZ_0eec368223fc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:17.276136+00:00
-- url     : https://prove2.me/theorems/a66ec310-3f09-5e17-b64d-46dd73957ed3
-- title:
--   P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer mem chart Ring Z 0eec368223fc: P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer mem chart Ring Z 0eec368223fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer mem chart Ring Z 0eec368223fc construction uses the P2 M Ground Theory Heights  Heights Targets Bounded Section Transfer mem chart Ring Z 0eec368223fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L104-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PBoundedSectionTransfer.lean#L104-L124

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

theorem P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_mem_chartRingZ_0eec368223fc {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {G : MRing ι} {δ : K → ℕ}
    (hG : IsMultiHomog G δ) : aeval y G * ∏ k, y ⟨k, c k⟩ ^ (-(δ k : ℤ)) ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BoundedSectionTransfer».«mem_chartRingZ» := P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_mem_chartRingZ_0eec368223fc
