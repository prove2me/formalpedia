-- Prove2me | Theorems.hex_81.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutBP_domination_at_zero_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.domination_at_zero_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:23:54.072229+00:00
-- url     : https://prove2.me/theorems/818db0fe-5efd-50b3-ac95-c881f6b095dc
-- title:
--   Cut BP: domination at zero holds
-- statement:
--   The Cut BP construction uses the domination at zero holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopDom.lean#L51-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopDom.lean#L51-L80

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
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

theorem Formalism.FourierDecayAlt.P.CutBP.domination_at_zero_holds : NFDomZero := by sorry
