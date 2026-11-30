-- Prove2me | Theorems.hex_cc.hex_66.Thm_GroundTheory_Automorphic_GL2Classical_realEmb_finEmb_mul
-- name    : GroundTheory.Automorphic.GL2Classical.realEmb_finEmb_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:29:27.62031+00:00
-- url     : https://prove2.me/theorems/cc668512-3ae5-5ee5-8884-f3790913a22b
-- title:
--   GL2 Classical: real Emb fin Emb mul
-- statement:
--   The GL2 Classical construction uses the real Emb fin Emb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L268-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ConstantTerm.lean#L268-L271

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

theorem GroundTheory.Automorphic.GL2Classical.realEmb_finEmb_mul (a c : GL (Fin 2) ℝ) (b d : FiniteAdelicGL ℚ 2) :
    realEmb a * finEmb ℚ 2 b * (realEmb c * finEmb ℚ 2 d) = realEmb (a * c) * finEmb ℚ 2 (b * d) := by sorry
