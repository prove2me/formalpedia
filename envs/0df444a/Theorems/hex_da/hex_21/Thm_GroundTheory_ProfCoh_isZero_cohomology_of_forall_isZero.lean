-- Prove2me | Theorems.hex_da.hex_21.Thm_GroundTheory_ProfCoh_isZero_cohomology_of_forall_isZero
-- name    : GroundTheory.ProfCoh.isZero_cohomology_of_forall_isZero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:22:05.304974+00:00
-- url     : https://prove2.me/theorems/da218729-d34a-5f0c-b313-1122affe0f36
-- title:
--   Prof Coh: is Zero cohomology of forall is Zero
-- statement:
--   The Prof Coh construction uses the is Zero cohomology of forall is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean#L34-L43

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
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
open CategoryTheory CategoryTheory.Limits groupCohomology IntermediateField
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.isZero_cohomology_of_forall_isZero (A : Rep.{u} k G) [IsDiscreteRep A] (n : ℕ)
    (h : ∀ U : OpenNormalSubgroup G,
      IsZero (groupCohomology (A.quotientToInvariants (U : Subgroup G)) n)) :
    IsZero (cohomology A n) := by sorry
