-- Prove2me | Theorems.hex_96.hex_9d.Thm_GroundTheory_ProfCoh_coindOfFun_injective
-- name    : GroundTheory.ProfCoh.coindOfFun_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:58.236703+00:00
-- url     : https://prove2.me/theorems/969d0238-c714-59b0-a67b-aa29467891af
-- title:
--   Prof Coh: coind Of Fun injective
-- statement:
--   The Prof Coh construction uses the coind Of Fun injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L372-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L372-L376

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] {H : OpenSubgroup G} {M : Rep.{u} k G}
variable [hN : (H : Subgroup G).Normal]

theorem GroundTheory.ProfCoh.coindOfFun_injective : Function.Injective (coindOfFun (H := H) (M := M)) := by sorry
