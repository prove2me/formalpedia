-- Prove2me | Theorems.hex_80.hex_1c.Thm_GlobalTheory_PSer_Laws_sz_mono
-- name    : GlobalTheory.PSer.Laws.sz_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:26:59.20287+00:00
-- url     : https://prove2.me/theorems/801c7734-d975-576d-ac6a-c9f77803e783
-- title:
--   Laws: sz mono
-- statement:
--   The Laws construction uses the sz mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius.lean#L69-L72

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

theorem GlobalTheory.PSer.Laws.sz_mono (h j : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℤ) :
    sz l h j r n ≤ sz l h j s n := by sorry
