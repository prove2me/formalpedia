-- Prove2me | Theorems.hex_71.hex_61.Thm_GroundTheory_Global_Modulus_congruenceSubgroup_le_ker_ideleSymbol_iff
-- name    : GroundTheory.Global.Modulus.congruenceSubgroup_le_ker_ideleSymbol_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:19.251469+00:00
-- url     : https://prove2.me/theorems/7161bf26-4463-56b3-8a6f-3521337d27cf
-- title:
--   Modulus: congruence Subgroup le ker idele Symbol iff
-- statement:
--   The Modulus construction uses the congruence Subgroup le ker idele Symbol iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L77-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/Conductor.lean#L77-L105

import Mathlib
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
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

theorem GroundTheory.Global.Modulus.congruenceSubgroup_le_ker_ideleSymbol_iff (𝔪 : Modulus K) :
    𝔪.congruenceSubgroup ≤ (ideleSymbol K L).ker ↔ conductor K L ∣ 𝔪 := by sorry
