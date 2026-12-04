-- Prove2me | Theorems.hex_a3.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutSE_rDSPolyProp_of_nice
-- name    : Formalism.FourierDecayAlt.P.CutSE.rDSPolyProp_of_nice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:42:06.062003+00:00
-- url     : https://prove2.me/theorems/a3b00d2f-2828-5b0c-bb2c-9bfe725fa484
-- title:
--   Cut SE: r DSPoly Prop of nice
-- statement:
--   The Cut SE construction uses the r DSPoly Prop of nice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSNicePoly.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSNicePoly.lean#L36-L37

import Definitions.hex_e1.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpRGrp
import Definitions.hex_cc.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPolyProp
import Definitions.hex_56.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSNicePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.rDSPolyProp_of_nice : RDSPolyProp := by sorry
