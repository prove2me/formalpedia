-- Prove2me | Theorems.hex_4d.hex_58.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_charClassProf
-- name    : GroundTheory.ProfCoh.cohomologyMapAlong_charClassProf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:45.505573+00:00
-- url     : https://prove2.me/theorems/4d58ffb5-519b-5d86-8026-ad7258a7c052
-- title:
--   Prof Coh: cohomology Map Along char Class Prof
-- statement:
--   The Prof Coh construction uses the cohomology Map Along char Class Prof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolNorm.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolNorm.lean#L38-L50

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
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem GroundTheory.ProfCoh.cohomologyMapAlong_charClassProf (φ : H →* G) (hφ : Continuous φ) (χ : Additive G →ₜ+ QZ) :
    (cohomologyMapAlong φ hφ (trivialIntResHom φ) 2).hom (charClassProf χ) =
      charClassProf (contCharComp χ φ hφ) := by sorry
