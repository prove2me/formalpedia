-- Prove2me | Theorems.hex_56.hex_df.Thm_GroundTheory_ProfCoh_unramifiedLevelInv_eq_of_brauerInflation_eq
-- name    : GroundTheory.ProfCoh.unramifiedLevelInv_eq_of_brauerInflation_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:17:05.851562+00:00
-- url     : https://prove2.me/theorems/56df259a-1f77-593b-8d2a-13950da80e20
-- title:
--   Prof Coh: unramified Level Inv eq of brauer Inflation eq
-- statement:
--   The Prof Coh construction uses the unramified Level Inv eq of brauer Inflation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantLevels.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantLevels.lean#L41-L61

import Mathlib
import Definitions.hex_f2.hex_ca.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
import Definitions.hex_7b.hex_51.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantLevels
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
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]

theorem GroundTheory.ProfCoh.unramifiedLevelInv_eq_of_brauerInflation_eq {m n : ℕ+}
    {y : groupCohomology (galUnits F (unramifiedLevel F Ω m)) 2}
    {z : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2}
    (h : (brauerInflation (unramifiedLevel F Ω m)).hom y =
      (brauerInflation (unramifiedLevel F Ω n)).hom z) :
    unramifiedLevelInv F Ω m y = unramifiedLevelInv F Ω n z := by sorry
