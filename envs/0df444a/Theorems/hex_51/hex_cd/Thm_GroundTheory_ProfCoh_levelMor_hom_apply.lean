-- Prove2me | Theorems.hex_51.hex_cd.Thm_GroundTheory_ProfCoh_levelMor_hom_apply
-- name    : GroundTheory.ProfCoh.levelMor_hom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:54:10.527857+00:00
-- url     : https://prove2.me/theorems/51cde875-2276-510f-a6df-3b1f2b0fa676
-- title:
--   Prof Coh: level Mor hom apply
-- statement:
--   The Prof Coh construction uses the level Mor hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/NormalFixingSubgroupGaloisClosure.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/NormalFixingSubgroupGaloisClosure.lean#L106-L108

import Mathlib
import Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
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
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
variable {K}
variable {F : FiniteSubfield} [Fact (K ≤ F)]

theorem GroundTheory.ProfCoh.levelMor_hom_apply [F.1.fixingSubgroup.Normal] (x : Additive (IdeleGroup F.1)) :
    (levelMor K F).hom x = Additive.ofMul (of F x.toMul) := by sorry

attribute [defeq] GroundTheory.ProfCoh.levelMor_hom_apply
