-- Prove2me | Theorems.hex_64.hex_07.Thm_GlobalTheory_PSer_Laws_norm_lam_le
-- name    : GlobalTheory.PSer.Laws.norm_lam_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:26:34.930011+00:00
-- url     : https://prove2.me/theorems/6407381b-0c2c-50a4-bdb5-d5c6f13318e0
-- title:
--   Laws: norm lam le
-- statement:
--   The Laws construction uses the norm lam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius.lean#L117-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius.lean#L117-L122

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.Laws
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PSer.Laws.norm_lam_le {h : ℕ} (hh : 1 ≤ h) (j : ℕ) {x : Fl l} {r : ℝ} (hx : ‖sh x‖ ≤ r) (hr : r < 1) :
    ‖lam h j x‖ ≤ gam l h j r := by sorry
