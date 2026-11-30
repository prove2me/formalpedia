-- Prove2me | Theorems.hex_69.hex_d0.Thm_Formalism_L2_Th1_E_AnalyticTransW_of
-- name    : Formalism.L2.Th1.E.AnalyticTransW_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:59:45.073313+00:00
-- url     : https://prove2.me/theorems/69d06fe9-58d6-5b75-bb36-7379f2c017cc
-- title:
--   E: Analytic Trans W of
-- statement:
--   The E construction uses the Analytic Trans W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L412-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L412-L422

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open TransW
open Classical

theorem Formalism.L2.Th1.E.AnalyticTransW_of (hS : AnalyticSysW) (hA : PtWAdd) (hZ : PtWZero) : AnalyticTransW := by sorry
