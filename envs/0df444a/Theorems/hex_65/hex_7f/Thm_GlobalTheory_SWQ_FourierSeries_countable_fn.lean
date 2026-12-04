-- Prove2me | Theorems.hex_65.hex_7f.Thm_GlobalTheory_SWQ_FourierSeries_countable_fn
-- name    : GlobalTheory.SWQ.FourierSeries.countable_fn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:37:37.843604+00:00
-- url     : https://prove2.me/theorems/657f3b92-5ed7-52ff-8dcd-775766990656
-- title:
--   Fourier Series: countable fn
-- statement:
--   The Fourier Series construction uses the countable fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicFourierSeriesOfSummableCoefficients.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicFourierSeriesOfSummableCoefficients.lean#L37-L39

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOneStatement
import Definitions.hex_96.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralAdelicVectorsCharacterOrthogonalityStatement
import Definitions.hex_06.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicPeriodicContinuousEqZeroOfFourierCoeffStatement
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicFourierSeriesOfSummableCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.FourierSeries

theorem GlobalTheory.SWQ.FourierSeries.countable_fn (F : Type) [Field F] [NumberField F] (N : ℕ) : Countable (Fin N → F) := by sorry
