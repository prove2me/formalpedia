-- Prove2me | Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
-- name    : GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:20:41.852039+00:00
-- url     : https://prove2.me/theorems/7ccf5bab-25be-5e5d-b5b4-54f2245e8464
-- title:
--   GL2 Classical: lift Equiv symm apply
-- statement:
--   The GL2 Classical construction uses the lift Equiv symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IsWeightLevelAdelicLift.lean#L320-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IsWeightLevelAdelicLift.lean#L320-L322

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_74.hex_44.Def_GroundTheory_AutomorphicForms_GL2Classical_Iwasawa
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} (k : ℤ)
variable (N) [NeZero N]
variable {N k}
variable (N k)
variable {N k}
variable (k)
variable {k}
variable (N k)
variable {N k}

theorem GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply (φ : weightLevelSpace N k) (z : ℍ) :
    (liftEquiv N k).symm φ z = descend k φ z := by sorry

attribute [defeq] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
