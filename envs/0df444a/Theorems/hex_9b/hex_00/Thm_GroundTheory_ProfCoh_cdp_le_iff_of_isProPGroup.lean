-- Prove2me | Theorems.hex_9b.hex_00.Thm_GroundTheory_ProfCoh_cdp_le_iff_of_isProPGroup
-- name    : GroundTheory.ProfCoh.cdp_le_iff_of_isProPGroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:48:58.695987+00:00
-- url     : https://prove2.me/theorems/9b00720b-3b49-530e-8642-2bd9c7bb91d9
-- title:
--   Prof Coh: cdp le iff of is Pro PGroup
-- statement:
--   The Prof Coh construction uses the cdp le iff of is Pro PGroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/NotDvdSuperIndexBotOfIsProPGroup.lean#L126-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/NotDvdSuperIndexBotOfIsProPGroup.lean#L126-L149

import Mathlib
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_b0.hex_50.Def_GroundTheory_ProfiniteCohomology_IsProPGroupSubgroupIffIsPGroupMap
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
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
open CategoryTheory Limits
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.cdp_le_iff_of_isProPGroup {p : ℕ} (hp : p.Prime) (hG : IsProPGroup p G) (n : ℕ) :
    cdp p G ≤ n ↔
      Subsingleton (cohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} (ZMod p))) (n + 1)) := by sorry
