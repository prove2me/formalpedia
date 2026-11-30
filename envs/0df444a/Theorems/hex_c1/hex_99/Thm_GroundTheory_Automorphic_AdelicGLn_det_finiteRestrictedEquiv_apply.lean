-- Prove2me | Theorems.hex_c1.hex_99.Thm_GroundTheory_Automorphic_AdelicGLn_det_finiteRestrictedEquiv_apply
-- name    : GroundTheory.Automorphic.AdelicGLn.det_finiteRestrictedEquiv_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:42:23.211932+00:00
-- url     : https://prove2.me/theorems/c199577e-27d0-539f-b1fa-c33e731dd164
-- title:
--   Adelic GLn: det finite Restricted Equiv apply
-- statement:
--   The Adelic GLn construction uses the det finite Restricted Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L196-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L196-L202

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

theorem GroundTheory.Automorphic.AdelicGLn.det_finiteRestrictedEquiv_apply (g : FiniteAdelicGL K n) (v : HeightOneSpectrum (𝓞 K)) :
    (Matrix.GeneralLinearGroup.det (finiteRestrictedEquiv K n g v : GL (Fin n) (v.adicCompletion K)) :
      v.adicCompletion K) = (Matrix.GeneralLinearGroup.det g : FiniteAdeleRing (𝓞 K) K) v := by sorry
