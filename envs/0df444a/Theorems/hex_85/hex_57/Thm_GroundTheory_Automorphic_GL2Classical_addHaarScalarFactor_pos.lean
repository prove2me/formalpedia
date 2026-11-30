-- Prove2me | Theorems.hex_85.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_addHaarScalarFactor_pos
-- name    : GroundTheory.Automorphic.GL2Classical.addHaarScalarFactor_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:08.744159+00:00
-- url     : https://prove2.me/theorems/8557f32d-ba44-5ce0-b091-3bd486b23423
-- title:
--   GL2 Classical: add Haar Scalar Factor pos
-- statement:
--   The GL2 Classical construction uses the add Haar Scalar Factor pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L283-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L283-L285

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.addHaarScalarFactor_pos :
    0 < Measure.addHaarScalarFactor ((infiniteAdeleMeasure ℚ).map realHomeomorph) volume := by sorry
