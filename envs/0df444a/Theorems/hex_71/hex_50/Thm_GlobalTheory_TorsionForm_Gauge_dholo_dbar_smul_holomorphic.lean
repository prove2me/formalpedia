-- Prove2me | Theorems.hex_71.hex_50.Thm_GlobalTheory_TorsionForm_Gauge_dholo_dbar_smul_holomorphic
-- name    : GlobalTheory.TorsionForm.Gauge.dholo_dbar_smul_holomorphic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:29.188475+00:00
-- url     : https://prove2.me/theorems/7150f5c1-10f8-4c5b-b862-90bff69542cf
-- title:
--   Gauge: dholo dbar smul holomorphic
-- statement:
--   The Gauge construction uses the dholo dbar smul holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionIsometry.lean#L17-L37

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

theorem GlobalTheory.TorsionForm.Gauge.dholo_dbar_smul_holomorphic {m : ℕ} {φ : Pt E g → ℂ} {s : Pt E g → Ext m} {P : Pt E g}
    (hφ : DifferentiableAt ℂ φ P) (hs : DifferentiableAt ℝ s P) (v : Pt E g) :
    d10 (fun Q => φ Q • s Q) P v = φ P • d10 s P v + fderiv ℝ φ P v • s P ∧
    d01 (fun Q => φ Q • s Q) P v = φ P • d01 s P v := by sorry
