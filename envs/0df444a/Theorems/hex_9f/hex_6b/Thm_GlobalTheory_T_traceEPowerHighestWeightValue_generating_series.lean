-- Prove2me | Theorems.hex_9f.hex_6b.Thm_GlobalTheory_T_traceEPowerHighestWeightValue_generating_series
-- name    : GlobalTheory.T.traceEPowerHighestWeightValue_generating_series
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:52:11.641884+00:00
-- url     : https://prove2.me/theorems/9f6bc278-b90d-5d09-9663-ec80f165fba8
-- title:
--   T: trace EPower Highest Weight Value generating series
-- statement:
--   The T construction uses the trace EPower Highest Weight Value generating series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceEPowerHighestWeightValueGeneratingSeriesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceEPowerHighestWeightValueGeneratingSeriesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_50.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceEPowerHighestWeightValueGeneratingSeries
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_5f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceEPowerHighestWeightValueGeneratingSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.traceEPowerHighestWeightValue_generating_series : ∀ (R : Type) [CommRing R] (N : ℕ) (μ : Fin N → R), (1 - PowerSeries.X * PowerSeries.mk (hcVal R μ)) * ∏ i, (1 - PowerSeries.C (shift R μ i) * PowerSeries.X) = ∏ i, (1 - PowerSeries.C (shift R μ i + 1) * PowerSeries.X) := by sorry
