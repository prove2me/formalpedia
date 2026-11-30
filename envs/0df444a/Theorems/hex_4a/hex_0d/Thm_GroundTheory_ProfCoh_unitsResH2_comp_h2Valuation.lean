-- Prove2me | Theorems.hex_4a.hex_0d.Thm_GroundTheory_ProfCoh_unitsResH2_comp_h2Valuation
-- name    : GroundTheory.ProfCoh.unitsResH2_comp_h2Valuation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:00.141267+00:00
-- url     : https://prove2.me/theorems/4a0d9242-ef8f-50a9-99d4-6c557e11541c
-- title:
--   Prof Coh: units Res H2 comp h2 Valuation
-- statement:
--   The Prof Coh construction uses the units Res H2 comp h2 Valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/UnramifiedRes.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/UnramifiedRes.lean#L95-L106

import Mathlib
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
import Definitions.hex_c8.hex_00.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_UnramifiedRes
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
open CategoryTheory GroundTheory.LocalField ValuativeRel
variable (K K' L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsUnramified K L] [Field K'] [Field L'] [Algebra K K'] [Algebra K L'] [Algebra K' L']
  [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
variable [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [ValuativeRel L']
  [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [ValuativeExtension K K']
  [ValuativeExtension K' L'] [ValuativeExtension L L'] [FiniteDimensional K K']
  [FiniteDimensional K' L'] [IsUnramified K' L']

theorem GroundTheory.ProfCoh.unitsResH2_comp_h2Valuation :
    unitsResH2 K K' L L' ≫ h2Valuation K' L' =
      h2Valuation K L ≫ groupCohomology.map (galRestrict K K' L L')
        (intMulRes (galRestrict K K' L L') (ramificationIndex K K')) 2 := by sorry
