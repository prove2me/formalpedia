-- Prove2me | Theorems.hex_db.hex_1e.Thm_GlobalTheory_ChartForm_exists_level_dvd
-- name    : GlobalTheory.ChartForm.exists_level_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:02:47.963895+00:00
-- url     : https://prove2.me/theorems/db1e739a-1329-564a-a054-eb131571873b
-- title:
--   Chart Form: exists level dvd
-- statement:
--   The Chart Form construction uses the exists level dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdDivGroupChartFormsBasisAndDifferential.lean#L143-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdDivGroupChartFormsBasisAndDifferential.lean#L143-L174

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdDivGroupChartFormsBasisAndDifferential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartForm
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ} (c : QLog.Chart G d)

theorem GlobalTheory.ChartForm.exists_level_dvd [IsAdicComplete (Ideal.span {(p : O)}) O] (m : ℕ) :
    ∃ n, ∀ a : Fin d → O, lvl c n a = 0 → ∀ i, (p : O) ^ m ∣ a i := by sorry
