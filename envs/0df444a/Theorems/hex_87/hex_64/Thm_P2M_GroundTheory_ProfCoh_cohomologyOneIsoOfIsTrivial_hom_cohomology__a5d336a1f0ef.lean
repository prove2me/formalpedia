-- Prove2me | Theorems.hex_87.hex_64.Thm_P2M_GroundTheory_ProfCoh_cohomologyOneIsoOfIsTrivial_hom_cohomology__a5d336a1f0ef
-- name    : P2M_GroundTheory_ProfCoh_cohomologyOneIsoOfIsTrivial_hom_cohomology__a5d336a1f0ef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:48.683739+00:00
-- url     : https://prove2.me/theorems/8764ecba-8afa-5911-8c95-24aac97c0a11
-- title:
--   P2 M Ground Theory Prof Coh cohomology One Iso Of Is Trivial hom cohomology  a5d336a1f0ef: P2 M Ground Theory Prof Coh cohomology One Iso Of Is Trivial hom cohomology  a5d336a1f0ef
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology One Iso Of Is Trivial hom cohomology  a5d336a1f0ef construction uses the P2 M Ground Theory Prof Coh cohomology One Iso Of Is Trivial hom cohomology  a5d336a1f0ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Characters.lean#L197-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/Characters.lean#L197-L213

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
variable (M : Type) [AddCommGroup M]

theorem P2M_GroundTheory_ProfCoh_cohomologyOneIsoOfIsTrivial_hom_cohomology__a5d336a1f0ef (z : _root_.GroundTheory.ProfCoh.cocycles (Rep.trivial ℤ G M) 1) (g : G) :
    ((cohomologyOneIsoOfIsTrivial G M).hom.hom ((cohomologyπ _ 1).hom z)).1 (Additive.ofMul g) =
      (((cochainsComplex (Rep.trivial ℤ G M)).iCycles 1).hom z).1 (fun _ => g) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyOneIsoOfIsTrivial_hom_cohomologyπ» := P2M_GroundTheory_ProfCoh_cohomologyOneIsoOfIsTrivial_hom_cohomology__a5d336a1f0ef
