-- Prove2me | Theorems.hex_4f.hex_0b.Thm_GroundTheory_ProfCoh_cohomologyTwoIntAddEquiv_symm_apply
-- name    : GroundTheory.ProfCoh.cohomologyTwoIntAddEquiv_symm_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:07:10.320066+00:00
-- url     : https://prove2.me/theorems/4f0b844e-c51e-57a0-bb25-ad0305eaa83a
-- title:
--   Prof Coh: cohomology Two Int Add Equiv symm apply
-- statement:
--   The Prof Coh construction uses the cohomology Two Int Add Equiv symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Characters.lean#L259-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Characters.lean#L259-L263

import Mathlib
import Definitions.hex_eb.hex_37.Def_GroundTheory_ProfiniteCohomology_CharactersDefs
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_a8.hex_51.Def_GroundTheory_TateCohomology_Characters
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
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
open CategoryTheory Limits MonoidalCategory groupCohomology
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.cohomologyTwoIntAddEquiv_symm_apply (χ : Additive G →ₜ+ QZ) :
    (cohomologyTwoIntAddEquiv G).symm χ =
      (δ (GroundTheory.GroupCoh.ratSES_shortExact G) 1 2 rfl).hom
        ((cohomologyOneRatModIntIso G).inv.hom χ) := by sorry
