-- Prove2me | Theorems.hex_82.hex_33.Thm_GroundTheory_ProfCoh_brauerInvEquiv_apply
-- name    : GroundTheory.ProfCoh.brauerInvEquiv_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:06:09.865483+00:00
-- url     : https://prove2.me/theorems/823343e1-d4d3-55bf-885b-e86dd94096c6
-- title:
--   Prof Coh: brauer Inv Equiv apply
-- statement:
--   The Prof Coh construction uses the brauer Inv Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantSplit.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantSplit.lean#L181-L182

import Mathlib
import Definitions.hex_7b.hex_51.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantLevels
import Definitions.hex_bb.hex_88.Def_GroundTheory_ProfiniteCohomology_CohomologyTwoIntAddEquivQZSymmApply
import Definitions.hex_03.hex_c4.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantSplit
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

theorem GroundTheory.ProfCoh.brauerInvEquiv_apply (x : galoisBrauerGroup F Ω) : brauerInvEquiv F Ω x = brauerInv F Ω x := by sorry

attribute [defeq] GroundTheory.ProfCoh.brauerInvEquiv_apply
