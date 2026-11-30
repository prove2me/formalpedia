-- Prove2me | Theorems.hex_6c.hex_23.Thm_GlobalTheory_BddAlg_bdd_add
-- name    : GlobalTheory.BddAlg.bdd_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:53:41.017228+00:00
-- url     : https://prove2.me/theorems/6c23cc14-612e-4ecd-9f70-817cf07d411f
-- title:
--   Bdd Alg: bdd add
-- statement:
--   The Bdd Alg construction uses the bdd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L56-L59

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

theorem GlobalTheory.BddAlg.bdd_add {S T : MvPowerSeries σ K} (h : Bdd S) (h' : Bdd T) : Bdd (S + T) := by sorry
