-- Prove2me | Theorems.hex_c2.hex_05.Thm_GlobalTheory_TorsionForm_Gauge_dholo_log_isometry
-- name    : GlobalTheory.TorsionForm.Gauge.dholo_log_isometry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:15.113713+00:00
-- url     : https://prove2.me/theorems/c20550aa-11cc-4e82-ab21-76313cc5ad14
-- title:
--   Gauge: dholo log isometry
-- statement:
--   The Gauge construction uses the dholo log isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L39-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L39-L86

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open Filter Topology Set
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.dholo_log_isometry {B : Set E} {h h' : Pt E g → ℝ} {φ : Pt E g → ℂ} {P : Pt E g}
    (hB : IsOpen B) (hP : P ∈ cov B g) (hφ : DifferentiableAt ℂ φ P)
    (hφ0 : ∀ Q ∈ cov B g, φ Q ≠ 0) (hh0 : ∀ Q ∈ cov B g, 0 < h Q) (hh : DifferentiableAt ℝ h P)
    (hiso : IsIsometry B h h' φ) (v : Pt E g) :
    d10 (fun Q => (Real.log (h' Q) : ℂ)) P v =
      d10 (fun Q => (Real.log (h Q) : ℂ)) P v - fderiv ℝ φ P v / φ P := by sorry
