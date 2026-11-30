-- Prove2me | Theorems.hex_a8.hex_5b.Thm_GroundTheory_Automorphic_GL2Classical_constantTerm_eq_setIntegral_fundamentalSet
-- name    : GroundTheory.Automorphic.GL2Classical.constantTerm_eq_setIntegral_fundamentalSet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:15.07014+00:00
-- url     : https://prove2.me/theorems/a85be156-43e2-5815-b379-1aac3c21b6d6
-- title:
--   GL2 Classical: constant Term eq set Integral fundamental Set
-- statement:
--   The GL2 Classical construction uses the constant Term eq set Integral fundamental Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L78-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L78-L95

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

theorem GroundTheory.Automorphic.GL2Classical.constantTerm_eq_setIntegral_fundamentalSet (φ : AdelicGL ℚ 2 → ℂ) (g : AdelicGL ℚ 2) :
    constantTerm 1 φ g = ∫ x in fundamentalSet ℚ, φ (unipAdele x * g) ∂adeleMeasure ℚ := by sorry
