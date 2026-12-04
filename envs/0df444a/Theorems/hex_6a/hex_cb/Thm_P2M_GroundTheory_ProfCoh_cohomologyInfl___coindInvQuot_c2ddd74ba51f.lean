-- Prove2me | Theorems.hex_6a.hex_cb.Thm_P2M_GroundTheory_ProfCoh_cohomologyInfl___coindInvQuot_c2ddd74ba51f
-- name    : P2M_GroundTheory_ProfCoh_cohomologyInfl___coindInvQuot_c2ddd74ba51f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:59.705792+00:00
-- url     : https://prove2.me/theorems/6acb5918-0b0a-5188-8cca-5faa868176a4
-- title:
--   P2 M Ground Theory Prof Coh cohomology Infl   coind Inv Quot c2ddd74ba51f: P2 M Ground Theory Prof Coh cohomology Infl   coind Inv Quot c2ddd74ba51f
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Infl   coind Inv Quot c2ddd74ba51f construction uses the P2 M Ground Theory Prof Coh cohomology Infl   coind Inv Quot c2ddd74ba51f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighInfl.lean#L235-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/HighInfl.lean#L235-L246

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_6f.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighInfl
import Theorems.hex_b5.hex_39.Thm_GroundTheory_ProfCoh_coindShortComplex_shortExact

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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem P2M_GroundTheory_ProfCoh_cohomologyInfl___coindInvQuot_c2ddd74ba51f (i j : ℕ) (hij : i + 1 = j)
    (x : cohomology (coindInvQuotShortComplex A N).X₃ i) :
    (cohomologyInfl A N j).hom ((δ (coindInvQuotShortComplex_shortExact A N) i j hij).hom x) =
      (δ (coindShortComplex_shortExact A) i j hij).hom
        ((cohomologyInfl (coindCokernel A) N i).hom ((cohomologyMap (coindInvQuotToInvariants A N) i).hom x)) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyInfl_δ_coindInvQuot» := P2M_GroundTheory_ProfCoh_cohomologyInfl___coindInvQuot_c2ddd74ba51f
