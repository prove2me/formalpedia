-- Prove2me | Theorems.hex_d2.hex_c8.Thm_GroundTheory_Global_Modulus_classGroupEquiv_primeClass
-- name    : GroundTheory.Global.Modulus.classGroupEquiv_primeClass
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:40.441674+00:00
-- url     : https://prove2.me/theorems/d2c843df-ec57-58ea-92fb-9a96a29fb345
-- title:
--   Modulus: class Group Equiv prime Class
-- statement:
--   The Modulus construction uses the class Group Equiv prime Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L169-L173

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus

theorem GroundTheory.Global.Modulus.classGroupEquiv_primeClass (v : HeightOneSpectrum (𝓞 K)) :
    classGroupEquiv (one.primeClass (not_dvd_one_ideal v)) =
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ := by sorry
