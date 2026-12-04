-- Prove2me | Theorems.hex_5f.hex_06.Thm_GroundTheory_ProfCoh_brauerInvZ_cohomologyULiftIntAddEquiv
-- name    : GroundTheory.ProfCoh.brauerInvZ_cohomologyULiftIntAddEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:59:56.785478+00:00
-- url     : https://prove2.me/theorems/5f068935-1cc5-5b25-a028-6c3cc5987b93
-- title:
--   Prof Coh: brauer Inv Z cohomology ULift Int Add Equiv
-- statement:
--   The Prof Coh construction uses the brauer Inv Z cohomology ULift Int Add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolDefs.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolDefs.lean#L51-L53

import Mathlib
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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
variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem GroundTheory.ProfCoh.brauerInvZ_cohomologyULiftIntAddEquiv (x : galoisBrauerGroup K Ω) :
    brauerInvZ K Ω (cohomologyULiftIntAddEquiv (galUnits.{0} K Ω) 2 x) = brauerInv K Ω x := by sorry
