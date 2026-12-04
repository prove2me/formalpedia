-- Prove2me | Theorems.hex_a5.hex_42.Thm_GroundTheory_Automorphic_GJGlobal_inv_centralSection_mul
-- name    : GroundTheory.Automorphic.GJGlobal.inv_centralSection_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:08:22.805748+00:00
-- url     : https://prove2.me/theorems/a5420caa-bef0-5da6-8346-8211734671f8
-- title:
--   GJGlobal: inv central Section mul
-- statement:
--   The GJGlobal construction uses the inv central Section mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalBound.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalBound.lean#L76-L85

import Mathlib
import Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.inv_centralSection_mul (t : {r : ℝ // 0 < r}) (x y : AdelicGLn.AdelicGL K n)
    (γ : GL (Fin n) K) :
    (centralSection K n t * x⁻¹ * AdelicGLn.diagonal K n γ * y)⁻¹ =
      centralSection K n t⁻¹ * y⁻¹ * AdelicGLn.diagonal K n γ⁻¹ * x := by sorry
