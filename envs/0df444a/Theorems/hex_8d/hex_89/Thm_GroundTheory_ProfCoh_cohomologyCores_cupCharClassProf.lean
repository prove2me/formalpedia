-- Prove2me | Theorems.hex_8d.hex_89.Thm_GroundTheory_ProfCoh_cohomologyCores_cupCharClassProf
-- name    : GroundTheory.ProfCoh.cohomologyCores_cupCharClassProf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:46.001236+00:00
-- url     : https://prove2.me/theorems/8d89552c-2d08-5597-95ca-a4ac2268a5a0
-- title:
--   Prof Coh: cohomology Cores cup Char Class Prof
-- statement:
--   The Prof Coh construction uses the cohomology Cores cup Char Class Prof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolNorm.lean#L156-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolNorm.lean#L156-L192

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Mathlib
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_53.hex_a6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolNorm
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
open CategoryTheory MonoidalCategory
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : OpenSubgroup G)

theorem GroundTheory.ProfCoh.cohomologyCores_cupCharClassProf (A : Rep ℤ G) [IsDiscreteRep A] (χ : Additive G →ₜ+ QZ)
    (a : (Rep.res (U : Subgroup G).subtype A).ρ.invariants) :
    (cohomologyCores U A 2).hom ((cupCharClassProf (Rep.res (U : Subgroup G).subtype A)
        (contCharComp χ (U : Subgroup G).subtype (continuous_subgroup_subtype _))).hom a) =
      (cupCharClassProf A χ).hom (invariantsNorm U A a) := by sorry
