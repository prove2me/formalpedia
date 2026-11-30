-- Prove2me | Theorems.hex_d1.hex_fe.Thm_Formalism_DworkPowerSeriesWeights_matching_bound
-- name    : Formalism.DworkPowerSeriesWeights.matching_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:36:45.596424+00:00
-- url     : https://prove2.me/theorems/d1fe41b8-d4fe-4e04-85ab-fb2a16732535
-- title:
--   Dwork Power Series Weights: matching bound
-- statement:
--   The Dwork Power Series Weights construction uses the matching bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/IntegralOperatorsOnJets.lean#L45-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/IntegralOperatorsOnJets.lean#L45-L81

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_4f.hex_18.Def_Formalism_GaussJetBounds_StatementQ
import Definitions.hex_6d.hex_fb.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffQuadSer
import Definitions.hex_9c.hex_e1.Def_Formalism_GaussJetBounds_GaussJetProofs_OneRow
import Definitions.hex_34.hex_ae.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAOp
import Definitions.hex_7b.hex_b3.Def_Formalism_GaussJetBounds_GaussJetProofs_IntegralOperatorsOnJets
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights

theorem Formalism.DworkPowerSeriesWeights.matching_bound : MatchBound.{u} := by sorry
