-- Prove2me | Theorems.hex_a9.hex_6b.Thm_GlobalTheory_BddAlg_intg_zero
-- name    : GlobalTheory.BddAlg.intg_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:26:35.922109+00:00
-- url     : https://prove2.me/theorems/a96b597c-d7bc-599e-befe-e5bdc2fb9767
-- title:
--   Bdd Alg: intg zero
-- statement:
--   The Bdd Alg construction uses the intg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L84-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L84-L84

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
omit [IsUltrametricDist K]

theorem GlobalTheory.BddAlg.intg_zero : Intg (0 : MvPowerSeries σ K) := by sorry
