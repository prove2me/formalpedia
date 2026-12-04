-- Prove2me | Theorems.hex_7b.hex_48.Thm_GroundTheory_ProfCoh_ClassFormation_inv_cupCharClassProf_invariantsNormLE
-- name    : GroundTheory.ProfCoh.ClassFormation.inv_cupCharClassProf_invariantsNormLE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:16.812532+00:00
-- url     : https://prove2.me/theorems/7b48f77e-28dc-542c-b2c6-7ff3f4a482ed
-- title:
--   Class Formation: inv cup Char Class Prof invariants Norm LE
-- statement:
--   The Class Formation construction uses the inv cup Char Class Prof invariants Norm LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolNorm.lean#L221-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolNorm.lean#L221-L239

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
  (C : Rep ℤ G)
variable [IsDiscreteRep C]

theorem GroundTheory.ProfCoh.ClassFormation.inv_cupCharClassProf_invariantsNormLE (F : ClassFormation C)
    (χ : Additive G →ₜ+ QZ) {U V : OpenSubgroup G} (h : V ≤ U)
    (a : (Rep.res (V : Subgroup G).subtype C).ρ.invariants) :
    F.inv U ((cupCharClassProf (Rep.res (U : Subgroup G).subtype C)
        (contCharComp χ (U : Subgroup G).subtype (continuous_subgroup_subtype _))).hom
          (invariantsNormLE C h a)) =
      F.inv V ((cupCharClassProf (Rep.res (V : Subgroup G).subtype C)
        (contCharComp χ (V : Subgroup G).subtype (continuous_subgroup_subtype _))).hom a) := by sorry
