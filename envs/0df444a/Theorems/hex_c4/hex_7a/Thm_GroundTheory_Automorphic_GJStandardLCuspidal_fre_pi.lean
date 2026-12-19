-- Prove2me | Theorems.hex_c4.hex_7a.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_fre_pi
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.fre_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:29:36.207147+00:00
-- url     : https://prove2.me/theorems/c47aaa57-eecd-5ef9-b882-09ed30fbbe59
-- title:
--   GJStandard LCuspidal: fre pi
-- statement:
--   The GJStandard LCuspidal construction uses the fre pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L218-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L218-L224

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
open AutomorphicForm AdelicGLn GLnLocal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Classical

theorem GroundTheory.Automorphic.GJStandardLCuspidal.fre_pi (v : HeightOneSpectrum (𝓞 K)) (x : GL (Fin n) (v.adicCompletion K))
    (w : HeightOneSpectrum (𝓞 K)) :
    finiteRestrictedEquiv K n (localEmbedding v x) w =
      Pi.mulSingle (M := fun u : HeightOneSpectrum (𝓞 K) => GL (Fin n) (u.adicCompletion K)) v x w := by sorry
