-- Prove2me | Theorems.hex_5f.hex_4a.Thm_GlobalTheory_KFinAvg_eq_one_of_re_trace
-- name    : GlobalTheory.KFinAvg.eq_one_of_re_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:44:17.667235+00:00
-- url     : https://prove2.me/theorems/5f4a7553-3aab-550d-980c-5055eddcefb2
-- title:
--   KFin Avg: eq one of re trace
-- statement:
--   The KFin Avg construction uses the eq one of re trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPeakProperties.lean#L38-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPeakProperties.lean#L38-L71

import Mathlib
import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPeakProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinAvg

theorem GlobalTheory.KFinAvg.eq_one_of_re_trace {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)))
    (ht : (Matrix.trace g).re = n) : g = 1 := by sorry
