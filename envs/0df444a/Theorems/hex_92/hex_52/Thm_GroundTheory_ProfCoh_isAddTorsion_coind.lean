-- Prove2me | Theorems.hex_92.hex_52.Thm_GroundTheory_ProfCoh_isAddTorsion_coind
-- name    : GroundTheory.ProfCoh.isAddTorsion_coind
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:05.439755+00:00
-- url     : https://prove2.me/theorems/9252256c-6041-547c-9165-293286d6530a
-- title:
--   Prof Coh: is Add Torsion coind
-- statement:
--   The Prof Coh construction uses the is Add Torsion coind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/CdpOpenSubgroupLe.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/CdpOpenSubgroupLe.lean#L14-L25

import Mathlib
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem GroundTheory.ProfCoh.isAddTorsion_coind (U : OpenSubgroup G) (B : Rep.{u} (ULift.{u} ℤ) (U : Subgroup G))
    [IsDiscreteRep B] (hB : IsAddTorsion B) :
    IsAddTorsion (Rep.coind (U : Subgroup G).subtype B) := by sorry
