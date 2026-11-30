-- Prove2me | Theorems.hex_a1.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x6_exists_sigma
-- name    : Formalism.FourierDecayAlt.P.S3x6.exists_sigma
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:24:03.181383+00:00
-- url     : https://prove2.me/theorems/a12be115-c629-4ea7-81f1-06f62af9041a
-- title:
--   S3x6: exists sigma
-- statement:
--   The S3x6 construction uses the exists sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L597-L632
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L597-L632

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
open Finset
variable (K : Type) [Field K] [Fintype K] (q : ℕ)

theorem Formalism.FourierDecayAlt.P.S3x6.exists_sigma (hq : Fintype.card K = q ^ 2) :
    ∃ σ : K →+* K, (∀ x, σ x = x ^ q) ∧ Inv σ := by sorry
