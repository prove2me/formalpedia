-- Prove2me | Theorems.hex_6b.hex_9a.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_toOne_one
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.toOne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:29:36.178615+00:00
-- url     : https://prove2.me/theorems/6b9a383a-39a1-5f6a-92c1-a5638a599ae8
-- title:
--   GJStandard LCuspidal: to One one
-- statement:
--   The GJStandard LCuspidal construction uses the to One one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L165-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L165-L166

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
open AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardLCuspidal.toOne_one : toOne (1 : AdelicGLn.AdelicGL K n) = 1 := by sorry
