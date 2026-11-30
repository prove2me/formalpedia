-- Prove2me | Theorems.hex_49.hex_5c.Thm_GroundTheory_Automorphic_AdelicGLn_det_finiteDiagonal
-- name    : GroundTheory.Automorphic.AdelicGLn.det_finiteDiagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:51:25.619405+00:00
-- url     : https://prove2.me/theorems/495c5001-79ba-5e06-8da6-7e9be9c3ffbe
-- title:
--   Adelic GLn: det finite Diagonal
-- statement:
--   The Adelic GLn construction uses the det finite Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L50-L56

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

theorem GroundTheory.Automorphic.AdelicGLn.det_finiteDiagonal (γ : GL (Fin n) K) :
    Matrix.GeneralLinearGroup.det (finiteDiagonal K n γ) =
      FiniteAdeleRing.unitEmbedding (𝓞 K) K (Matrix.GeneralLinearGroup.det γ) := by sorry
