-- Prove2me | Theorems.hex_8e.hex_b0.Thm_P2M_GroundTheory_ProfCoh_homRep___apply_bb4f3770e35d
-- name    : P2M_GroundTheory_ProfCoh_homRep___apply_bb4f3770e35d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:17:45.7022+00:00
-- url     : https://prove2.me/theorems/8eb09229-cae5-5da5-b831-730e2150bf61
-- title:
--   P2 M Ground Theory Prof Coh hom Rep   apply bb4f3770e35d: P2 M Ground Theory Prof Coh hom Rep   apply bb4f3770e35d
-- statement:
--   The P2 M Ground Theory Prof Coh hom Rep   apply bb4f3770e35d construction uses the P2 M Ground Theory Prof Coh hom Rep   apply bb4f3770e35d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CoprimeTwist.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CoprimeTwist.lean#L18-L20

import Mathlib
import Definitions.hex_11.hex_f9.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyMapTensorRightMorCompCohomologyConj
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Representation
universe u
variable {k G : Type u} [Field k] [Group G]

theorem P2M_GroundTheory_ProfCoh_homRep___apply_bb4f3770e35d (T M : Rep.{u} k G) (g : G) (f : T →ₗ[k] M) :
    (homRep T M).ρ g f = M.ρ g ∘ₗ f ∘ₗ T.ρ g⁻¹ := by sorry

alias «GroundTheory».«ProfCoh».«homRep_ρ_apply» := P2M_GroundTheory_ProfCoh_homRep___apply_bb4f3770e35d
