-- Prove2me | Theorems.hex_d3.hex_65.Thm_GroundTheory_Global_Modulus_map_congruenceSubgroup_le_range_ideleClassNorm_iff
-- name    : GroundTheory.Global.Modulus.map_congruenceSubgroup_le_range_ideleClassNorm_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:49:49.234358+00:00
-- url     : https://prove2.me/theorems/d3650336-3cb3-558f-aed1-6571d921913f
-- title:
--   Modulus: map congruence Subgroup le range idele Class Norm iff
-- statement:
--   The Modulus construction uses the map congruence Subgroup le range idele Class Norm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L107-L112

import Mathlib
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function
open scoped NumberField.LiesOver
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K]
variable (K) (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
variable {K}
open GroundTheory.Global.Modulus

theorem GroundTheory.Global.Modulus.map_congruenceSubgroup_le_range_ideleClassNorm_iff (𝔪 : Modulus K) :
    𝔪.congruenceSubgroup.map (IdeleClassGroup.mk K) ≤ (ideleClassNorm K L).range ↔
      conductor K L ∣ 𝔪 := by sorry
