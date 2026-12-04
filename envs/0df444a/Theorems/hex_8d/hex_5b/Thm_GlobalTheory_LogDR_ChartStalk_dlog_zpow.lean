-- Prove2me | Theorems.hex_8d.hex_5b.Thm_GlobalTheory_LogDR_ChartStalk_dlog_zpow
-- name    : GlobalTheory.LogDR.ChartStalk.dlog_zpow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:45:47.825591+00:00
-- url     : https://prove2.me/theorems/8d5b6230-efba-5c94-a1e0-bac11fe29c87
-- title:
--   Chart Stalk: dlog zpow
-- statement:
--   The Chart Stalk construction uses the dlog zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFormsEqChartForms.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFormsEqChartForms.lean#L59-L61

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFormsEqChartForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.ChartStalk
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.ChartStalk.dlog_zpow (g : Kˣ) (m : ℤ) : dlog (g ^ m) = m • dlog g := by sorry
