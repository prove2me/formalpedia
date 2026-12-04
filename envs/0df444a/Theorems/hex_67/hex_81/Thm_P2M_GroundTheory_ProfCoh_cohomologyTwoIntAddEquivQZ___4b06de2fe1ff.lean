-- Prove2me | Theorems.hex_67.hex_81.Thm_P2M_GroundTheory_ProfCoh_cohomologyTwoIntAddEquivQZ___4b06de2fe1ff
-- name    : P2M_GroundTheory_ProfCoh_cohomologyTwoIntAddEquivQZ___4b06de2fe1ff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:16:55.390264+00:00
-- url     : https://prove2.me/theorems/6781c335-72a9-527d-b0be-59f781a69c35
-- title:
--   P2 M Ground Theory Prof Coh cohomology Two Int Add Equiv QZ   4b06de2fe1ff: P2 M Ground Theory Prof Coh cohomology Two Int Add Equiv QZ   4b06de2fe1ff
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Two Int Add Equiv QZ   4b06de2fe1ff construction uses the P2 M Ground Theory Prof Coh cohomology Two Int Add Equiv QZ   4b06de2fe1ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyTwoIntAddEquivQZSymmApply.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyTwoIntAddEquivQZSymmApply.lean#L87-L92

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_bb.hex_88.Def_GroundTheory_ProfiniteCohomology_CohomologyTwoIntAddEquivQZSymmApply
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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {σ : G}

theorem P2M_GroundTheory_ProfCoh_cohomologyTwoIntAddEquivQZ___4b06de2fe1ff (hσ : IsZHatGenerator σ) (χ : Additive G →ₜ+ QZ) :
    cohomologyTwoIntAddEquivQZ hσ
      ((δ (GroundTheory.GroupCoh.ratSES_shortExact G) 1 2 rfl).hom
        ((cohomologyOneRatModIntIso G).inv.hom χ)) = χ (Additive.ofMul σ) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyTwoIntAddEquivQZ_δ» := P2M_GroundTheory_ProfCoh_cohomologyTwoIntAddEquivQZ___4b06de2fe1ff
