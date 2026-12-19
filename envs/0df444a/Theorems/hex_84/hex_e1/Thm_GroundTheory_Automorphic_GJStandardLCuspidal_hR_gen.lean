-- Prove2me | Theorems.hex_84.hex_e1.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_hR_gen
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.hR_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:29:38.067663+00:00
-- url     : https://prove2.me/theorems/84e1c795-689f-59c3-9d76-9a9b5b041c21
-- title:
--   GJStandard LCuspidal: h R gen
-- statement:
--   The GJStandard LCuspidal construction uses the h R gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L414-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L414-L418

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical

theorem GroundTheory.Automorphic.GJStandardLCuspidal.hR_gen {A H : Type*} [Group A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : A → H → H)
    (hTmul : ∀ a b v, T (a * b) v = T a (T b v)) (hTi : ∀ a v w, inner ℂ (T a v) (T a w) = inner ℂ v w)
    (e g : A) (hc : g * e = e * g) (p q : H) : inner ℂ (T e p) (T g (T e q)) = inner ℂ p (T g q) := by sorry
