-- Prove2me | Theorems.hex_c5.hex_86.Thm_GroundTheory_Automorphic_GL2Classical_unipAdele_algebraMap
-- name    : GroundTheory.Automorphic.GL2Classical.unipAdele_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:29:16.645828+00:00
-- url     : https://prove2.me/theorems/c586215c-b1bf-50f6-b6a1-2b264234177e
-- title:
--   GL2 Classical: unip Adele algebra Map
-- statement:
--   The GL2 Classical construction uses the unip Adele algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L49-L51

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

theorem GroundTheory.Automorphic.GL2Classical.unipAdele_algebraMap (q : ℚ) :
    unipAdele (algebraMap ℚ 𝔸[ℚ] q) = diagonal ℚ 2 (unipGL (n := 2) (r := 1) fun _ => q) := by sorry
