-- Prove2me | Theorems.hex_c8.hex_b5.Thm_GlobalTheory_PSer_row_lam_sub_untilt_rowT
-- name    : GlobalTheory.PSer.row_lam_sub_untilt_rowT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:46:00.33318+00:00
-- url     : https://prove2.me/theorems/c8b559b0-6556-5904-86fd-dda7898300a0
-- title:
--   PSer: row lam sub untilt row T
-- statement:
--   The PSer construction uses the row lam sub untilt row T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltedSeriesRowSubUntiltTruncatedAdditiveRow.lean#L15-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltedSeriesRowSubUntiltTruncatedAdditiveRow.lean#L15-L68

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Definitions.hex_7f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomTiltMapTiltFrobeniusIntegerPowerStatement
import Definitions.hex_de.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUntiltExtensionFinsetSumSubLeStatement
import Definitions.hex_38.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltedSeriesRowSubUntiltTruncatedAdditiveRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per GlobalTheory.PSer Finset
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.row_lam_sub_untilt_rowT : ∀ (l : ℕ) [Fact l.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CharP F l]
    [PerfectRing F l] (ι : Fl l →+* F) (tsh : F →*₀ ℂ_[l]),
    (∀ z, ‖tsh z‖ = ‖z‖) → (∀ x, tsh (ι x) = sh x) → (∀ z : F, ‖z‖ ≤ 1 → ∃ x, ι x = z) →
    ∀ (h : ℕ) (m x : Fin h → Fl l) (ϖ : F) (K : ℕ) (τ : Fin h → ℝ) (r : Fin h), 1 ≤ h → tsh ϖ = l →
      (∀ j, ‖sh (x j)‖ < 1) →
      (∀ (j : Fin h) (n : ℤ), ‖GlobalTheory.PMonE.term l ϖ (fun j => ι (m j)) (fun j => ι (x j)) r j n‖ ≤ τ r ∧
        ((K : ℤ) < |n| → ‖GlobalTheory.PMonE.term l ϖ (fun j => ι (m j)) (fun j => ι (x j)) r j n‖ ≤ τ r / l)) →
      ‖∑ j, sh (m j) * lam h r (x j) - tsh (GlobalTheory.PMonE.rowT l ϖ (fun j => ι (m j)) K (fun j => ι (x j)) r)‖
        ≤ ‖(l : ℂ_[l])‖ * τ r := by sorry
