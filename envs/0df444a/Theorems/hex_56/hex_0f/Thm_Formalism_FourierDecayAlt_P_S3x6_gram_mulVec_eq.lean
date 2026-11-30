-- Prove2me | Theorems.hex_56.hex_0f.Thm_Formalism_FourierDecayAlt_P_S3x6_gram_mulVec_eq
-- name    : Formalism.FourierDecayAlt.P.S3x6.gram_mulVec_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:10:55.753454+00:00
-- url     : https://prove2.me/theorems/560f82ef-02e2-4bcb-8480-678e25e3ae18
-- title:
--   S3x6: gram mul Vec eq
-- statement:
--   The S3x6 construction uses the gram mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L219-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L219-L222

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_43.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictOrthogonalComplementNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x6
open Module
variable {K : Type} [Field K] {σ : K →+* K}
variable {V : Type} [AddCommGroup V] [Module K V]

theorem Formalism.FourierDecayAlt.P.S3x6.gram_mulVec_eq (h : V →ₛₗ[σ] V →ₗ[K] K) {ι : Type} [Fintype ι] (x : ι → V) (c : ι → K)
    (i : ι) : (gramMatrix h x).mulVec c i = h (x i) (∑ j, c j • x j) := by sorry
