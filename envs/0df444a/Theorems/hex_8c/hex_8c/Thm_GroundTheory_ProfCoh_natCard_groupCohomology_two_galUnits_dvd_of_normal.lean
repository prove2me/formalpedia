-- Prove2me | Theorems.hex_8c.hex_8c.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_galUnits_dvd_of_normal
-- name    : GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_dvd_of_normal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:40.442549+00:00
-- url     : https://prove2.me/theorems/8c8cbff7-3c54-53f7-826c-91cf5fd60012
-- title:
--   Prof Coh: nat Card group Cohomology two gal Units dvd of normal
-- statement:
--   The Prof Coh construction uses the nat Card group Cohomology two gal Units dvd of normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderBound.lean#L45-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderBound.lean#L45-L72

import Mathlib
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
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
open CategoryTheory CategoryTheory.Limits IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_dvd_of_normal (N : Subgroup Gal(L/K)) [N.Normal]
    (hLE : Nat.card (groupCohomology (galUnits.{u} (fixedField N) L) 2) ∣
      Module.finrank (fixedField N) L)
    (hEK : Nat.card (groupCohomology (galUnits.{u} K (fixedField N)) 2) ∣
      Module.finrank K (fixedField N)) :
    Nat.card (groupCohomology (galUnits.{u} K L) 2) ∣ Module.finrank K L := by sorry
