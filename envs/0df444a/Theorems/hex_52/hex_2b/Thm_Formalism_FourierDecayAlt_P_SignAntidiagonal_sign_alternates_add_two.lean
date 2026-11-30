-- Prove2me | Theorems.hex_52.hex_2b.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_sign_alternates_add_two
-- name    : Formalism.FourierDecayAlt.P.SignAntidiagonal.sign_alternates_add_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T19:44:11.004371+00:00
-- url     : https://prove2.me/theorems/522b2309-3b71-4af7-b894-16cfde4f3b92
-- title:
--   Sign Antidiagonal: sign alternates add two
-- statement:
--   The Sign Antidiagonal construction uses the sign alternates add two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ScalarInverseSimplification.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ScalarInverseSimplification.lean#L9-L21

import Definitions.hex_d3.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictMonoSnoc
import Definitions.hex_58.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarInverseSimplification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.SignAntidiagonal.sign_alternates_add_two (s : ℕ) : sgnW (s + 2) = - sgnW s := by sorry
