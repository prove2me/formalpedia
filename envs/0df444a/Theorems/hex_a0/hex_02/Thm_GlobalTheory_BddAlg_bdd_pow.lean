-- Prove2me | Theorems.hex_a0.hex_02.Thm_GlobalTheory_BddAlg_bdd_pow
-- name    : GlobalTheory.BddAlg.bdd_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:22.598241+00:00
-- url     : https://prove2.me/theorems/a0026a65-13d2-52bf-b99c-4c3353d49a89
-- title:
--   Bdd Alg: bdd pow
-- statement:
--   The Bdd Alg construction uses the bdd pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L102-L105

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

theorem GlobalTheory.BddAlg.bdd_pow {S : MvPowerSeries σ K} (h : Bdd S) (n : ℕ) : Bdd (S ^ n) := by sorry
