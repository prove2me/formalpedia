-- Prove2me | Theorems.hex_b4.hex_67.Thm_GlobalTheory_BddAlg_bdd_C
-- name    : GlobalTheory.BddAlg.bdd_C
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:53:22.741684+00:00
-- url     : https://prove2.me/theorems/b467e81c-4a5e-403b-8940-14c0dfde1072
-- title:
--   Bdd Alg: bdd C
-- statement:
--   The Bdd Alg construction uses the bdd C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L72-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L72-L72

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

theorem GlobalTheory.BddAlg.bdd_C (a : K) : Bdd (MvPowerSeries.C a : MvPowerSeries σ K) := by sorry
