-- Prove2me | Theorems.hex_9a.hex_c7.Thm_GroundTheory_ProfCoh_unitsInfl_eq
-- name    : GroundTheory.ProfCoh.unitsInfl_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:44.345635+00:00
-- url     : https://prove2.me/theorems/9ac7c3cb-9f46-52af-a327-c8632e932736
-- title:
--   Prof Coh: units Infl eq
-- statement:
--   The Prof Coh construction uses the units Infl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderInfRes.lean#L177-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderInfRes.lean#L177-L192

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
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
open CategoryTheory CategoryTheory.Limits
universe u
variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]
variable [Normal K F]
variable [FiniteDimensional K M] [IsGalois K M]

theorem GroundTheory.ProfCoh.unitsInfl_eq (n : ℕ) :
    unitsInfl K F M n = (galQuotientCohomologyIso K F M n).hom ≫
      GroundTheory.GroupCoh.inflation (galUnits.{u} K M) (galFixing K F M) n := by sorry
