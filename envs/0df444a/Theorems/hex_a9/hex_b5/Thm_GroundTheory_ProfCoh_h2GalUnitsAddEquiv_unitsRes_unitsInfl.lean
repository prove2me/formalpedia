-- Prove2me | Theorems.hex_a9.hex_b5.Thm_GroundTheory_ProfCoh_h2GalUnitsAddEquiv_unitsRes_unitsInfl
-- name    : GroundTheory.ProfCoh.h2GalUnitsAddEquiv_unitsRes_unitsInfl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:04:54.911153+00:00
-- url     : https://prove2.me/theorems/a9b540bb-e2c7-5104-a259-b5cd66651ab2
-- title:
--   Prof Coh: h2 Gal Units Add Equiv units Res units Infl
-- statement:
--   The Prof Coh construction uses the h2 Gal Units Add Equiv units Res units Infl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FinrankLeNatCardGroupCohomologyTwoGalUnits.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FinrankLeNatCardGroupCohomologyTwoGalUnits.lean#L22-L35

import Mathlib
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_e3.hex_a8.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderScalars
import Definitions.hex_c8.hex_00.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_UnramifiedRes
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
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
open CategoryTheory CategoryTheory.Limits groupCohomology GroundTheory.LocalField ValuativeRel
  IntermediateField
variable (K K' L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsUnramified K L] [Field K'] [Field L'] [Algebra K K'] [Algebra K L'] [Algebra K' L']
  [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L'] [Normal K L]

theorem GroundTheory.ProfCoh.h2GalUnitsAddEquiv_unitsRes_unitsInfl (y : groupCohomology (galUnits K L) 2) :
    h2GalUnitsAddEquiv K' L' ((unitsInfl K L L' 2 ≫ unitsRes K K' L' 2).hom y) =
      (unitsResH2 K K' L L').hom (h2GalUnitsAddEquiv K L y) := by sorry
