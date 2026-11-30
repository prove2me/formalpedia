-- Prove2me | Theorems.hex_53.hex_6a.Thm_GlobalTheory_BddAlg_bdd_sub
-- name    : GlobalTheory.BddAlg.bdd_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:52.371127+00:00
-- url     : https://prove2.me/theorems/536a43f6-3b33-477f-8582-d3c015fd1de1
-- title:
--   Bdd Alg: bdd sub
-- statement:
--   The Bdd Alg construction uses the bdd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L61-L64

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

theorem GlobalTheory.BddAlg.bdd_sub {S T : MvPowerSeries σ K} (h : Bdd S) (h' : Bdd T) : Bdd (S - T) := by sorry
