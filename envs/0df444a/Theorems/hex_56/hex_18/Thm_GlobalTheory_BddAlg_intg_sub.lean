-- Prove2me | Theorems.hex_56.hex_18.Thm_GlobalTheory_BddAlg_intg_sub
-- name    : GlobalTheory.BddAlg.intg_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:35.979522+00:00
-- url     : https://prove2.me/theorems/56183bed-c8d2-4858-a3df-45abd2c8bc30
-- title:
--   Bdd Alg: intg sub
-- statement:
--   The Bdd Alg construction uses the intg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L48-L50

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

theorem GlobalTheory.BddAlg.intg_sub {S T : MvPowerSeries σ K} (h : Intg S) (h' : Intg T) : Intg (S - T) := by sorry
