-- Prove2me | Theorems.hex_83.hex_6b.Thm_Formalism_FourierDecayAlt_P_S3x6_c_count
-- name    : Formalism.FourierDecayAlt.P.S3x6.c_count
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:47:20.209246+00:00
-- url     : https://prove2.me/theorems/836bfc08-8025-4e27-9bd8-f585b0a81572
-- title:
--   S3x6: c count
-- statement:
--   The S3x6 construction uses the c count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L677-L709
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L677-L709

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

theorem Formalism.FourierDecayAlt.P.S3x6.c_count [DecidableEq K] (hq : Fintype.card K = q ^ 2) (n : ℕ) : ∀ c : K, c ^ q = c →
    (q : ℤ) * (univ.filter (fun w : Fin n → K => ∑ i, w i ^ q * w i = c)).card =
      if c = 0 then (q : ℤ) ^ (2 * n) + (-1) ^ n * (q - 1) * q ^ n else q ^ n * (q ^ n - (-1) ^ n) := by sorry
