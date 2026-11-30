-- Prove2me | Theorems.hex_76.hex_2c.Thm_GroundTheory_Automorphic_AdelicGLn_finiteRestrictedEquiv_symm_apply
-- name    : GroundTheory.Automorphic.AdelicGLn.finiteRestrictedEquiv_symm_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:27.634083+00:00
-- url     : https://prove2.me/theorems/762c98ae-fda4-5374-8411-6b275c87866b
-- title:
--   Adelic GLn: finite Restricted Equiv symm apply
-- statement:
--   The Adelic GLn construction uses the finite Restricted Equiv symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L146-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L146-L150

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}

theorem GroundTheory.Automorphic.AdelicGLn.finiteRestrictedEquiv_symm_apply (y : FiniteRestrictedGL K n) (w : HeightOneSpectrum (𝓞 K))
    (a b : Fin n) :
    ((finiteRestrictedEquiv K n).symm y : FiniteAdelicGL K n) a b w =
      (y w : GL (Fin n) (w.adicCompletion K)) a b := by sorry
