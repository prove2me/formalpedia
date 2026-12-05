-- Prove2me | Theorems.hex_74.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutBP_top_identity_of_domination_limits
-- name    : Formalism.FourierDecayAlt.P.CutBP.top_identity_of_domination_limits
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:31:24.463236+00:00
-- url     : https://prove2.me/theorems/74e7a0cc-584a-5143-95e3-d374ffcb6b64
-- title:
--   Cut BP: top identity of domination limits
-- statement:
--   The Cut BP construction uses the top identity of domination limits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPairPtw.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPairPtw.lean#L66-L68

import Definitions.hex_9e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFId
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
import Definitions.hex_09.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPairPtw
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

theorem Formalism.FourierDecayAlt.P.CutBP.top_identity_of_domination_limits (hA : P5.ThmPActual) (h3 : NFTopDomAll) (s1 : NFPolFormAll) (s4 : NFBetaLimAll) :
    NFTopIdAll := by sorry
