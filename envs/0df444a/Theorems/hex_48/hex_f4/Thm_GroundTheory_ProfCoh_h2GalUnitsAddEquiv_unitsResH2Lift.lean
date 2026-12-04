-- Prove2me | Theorems.hex_48.hex_f4.Thm_GroundTheory_ProfCoh_h2GalUnitsAddEquiv_unitsResH2Lift
-- name    : GroundTheory.ProfCoh.h2GalUnitsAddEquiv_unitsResH2Lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:47:54.853825+00:00
-- url     : https://prove2.me/theorems/48f44939-9e19-5028-ba14-ce41cea0222c
-- title:
--   Prof Coh: h2 Gal Units Add Equiv units Res H2 Lift
-- statement:
--   The Prof Coh construction uses the h2 Gal Units Add Equiv units Res H2 Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantRes.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantRes.lean#L35-L45

import Mathlib
import Definitions.hex_03.hex_c4.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantSplit
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction
import Definitions.hex_1c.hex_52.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantRes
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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (K K' L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsUnramified K L] [Field K'] [Field L'] [Algebra K K'] [Algebra K L'] [Algebra K' L']
  [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']

theorem GroundTheory.ProfCoh.h2GalUnitsAddEquiv_unitsResH2Lift (y : groupCohomology (galUnits K L) 2) :
    h2GalUnitsAddEquiv K' L' ((unitsResH2Lift K K' L L').hom y) =
      (unitsResH2 K K' L L').hom (h2GalUnitsAddEquiv K L y) := by sorry
