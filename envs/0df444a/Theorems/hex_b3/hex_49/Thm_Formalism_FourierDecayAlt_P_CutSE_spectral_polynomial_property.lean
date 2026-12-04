-- Prove2me | Theorems.hex_b3.hex_49.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_polynomial_property
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_polynomial_property
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:22:37.304719+00:00
-- url     : https://prove2.me/theorems/b349cc7d-c873-510f-865f-32abe8dd50bf
-- title:
--   Cut SE: spectral polynomial property
-- statement:
--   The Cut SE construction uses the spectral polynomial property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPolyProp.lean#L90-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPolyProp.lean#L90-L119

import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Definitions.hex_cc.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPolyProp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_polynomial_property : RDSPolyProp := by sorry
