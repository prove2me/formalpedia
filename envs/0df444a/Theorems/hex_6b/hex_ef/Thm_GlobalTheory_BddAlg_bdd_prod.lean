-- Prove2me | Theorems.hex_6b.hex_ef.Thm_GlobalTheory_BddAlg_bdd_prod
-- name    : GlobalTheory.BddAlg.bdd_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:43.035287+00:00
-- url     : https://prove2.me/theorems/6bef5344-7d67-4a25-aa7d-a0e903199c6f
-- title:
--   Bdd Alg: bdd prod
-- statement:
--   The Bdd Alg construction uses the bdd prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesIntegralBoundedClosure.lean#L93-L95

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

theorem GlobalTheory.BddAlg.bdd_prod {ι : Type} (t : Finset ι) (f : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ t, Bdd (f i)) : Bdd (∏ i ∈ t, f i) := by sorry
