-- Prove2me | Theorems.hex_bc.hex_ef.Thm_GroundTheory_Global_IsUnramifiedEverywhere_of_le
-- name    : GroundTheory.Global.IsUnramifiedEverywhere.of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:49:20.584625+00:00
-- url     : https://prove2.me/theorems/bcef796b-bc08-55cb-adfa-fb7179582df0
-- title:
--   Is Unramified Everywhere: of le
-- statement:
--   The Is Unramified Everywhere construction uses the of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L93-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L93-L111

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Theorems.hex_c6.hex_8c.Thm_GroundTheory_LocalField_IsTameSubextension_of_le
import Theorems.hex_85.hex_bd.Thm_GroundTheory_LocalField_IsUnramified_of_le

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
variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]

theorem GroundTheory.Global.IsUnramifiedEverywhere.of_le {E M : IntermediateField K Ω} (hEM : E ≤ M) [FiniteDimensional K M]
    (hM : IsUnramifiedEverywhere K M) : IsUnramifiedEverywhere K E := by sorry
