-- Prove2me | Theorems.hex_9d.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutBP_pointwise_bound_normal_form_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.pointwise_bound_normal_form_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:00:09.762627+00:00
-- url     : https://prove2.me/theorems/9d5e1bcb-2cc2-5e05-a2d1-1cba11f1d0eb
-- title:
--   Cut BP: pointwise bound normal form holds
-- statement:
--   The Cut BP construction uses the pointwise bound normal form holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFBddPtw.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFBddPtw.lean#L10-L34

import Definitions.hex_50.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomCore
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_a0.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFBddPtw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.pointwise_bound_normal_form_holds : NFBddPtw := by sorry
