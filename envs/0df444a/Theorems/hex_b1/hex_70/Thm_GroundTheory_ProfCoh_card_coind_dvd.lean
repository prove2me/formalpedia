-- Prove2me | Theorems.hex_b1.hex_70.Thm_GroundTheory_ProfCoh_card_coind_dvd
-- name    : GroundTheory.ProfCoh.card_coind_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:51:23.642132+00:00
-- url     : https://prove2.me/theorems/b1703e10-5b4f-5b7f-abcd-075005bc619e
-- title:
--   Prof Coh: card coind dvd
-- statement:
--   The Prof Coh construction uses the card coind dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/EulerChar.lean#L214-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/EulerChar.lean#L214-L217

import Mathlib
import Definitions.hex_dc.hex_b2.Def_GroundTheory_ProfiniteCohomology_EulerCharDefs
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (U : OpenSubgroup G)

theorem GroundTheory.ProfCoh.card_coind_dvd (B : Rep.{u} k (U : Subgroup G)) [Finite B] :
    Nat.card (Rep.coind (U : Subgroup G).subtype B) ∣ Nat.card B ^ (U : Subgroup G).index := by sorry
