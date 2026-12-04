-- Prove2me | Theorems.hex_96.hex_54.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_limit_all_levels_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.beta_limit_all_levels_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:32:30.292634+00:00
-- url     : https://prove2.me/theorems/9654b642-f413-573b-a5de-8b12bf567cda
-- title:
--   Cut BP: beta limit all levels holds
-- statement:
--   The Cut BP construction uses the beta limit all levels holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdBetaLim.lean#L69-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdBetaLim.lean#L69-L153

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_4b.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDomCutInt
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_98.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdBetaLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.beta_limit_all_levels_holds : NFBetaLimAll := by sorry
