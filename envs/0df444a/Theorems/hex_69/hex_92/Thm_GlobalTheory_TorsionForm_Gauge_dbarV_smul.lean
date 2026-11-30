-- Prove2me | Theorems.hex_69.hex_92.Thm_GlobalTheory_TorsionForm_Gauge_dbarV_smul
-- name    : GlobalTheory.TorsionForm.Gauge.dbarV_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:27.107805+00:00
-- url     : https://prove2.me/theorems/69920e70-071c-4cc3-a798-10a01bbe8b07
-- title:
--   Gauge: dbar V smul
-- statement:
--   The Gauge construction uses the dbar V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L55-L61

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.dbarV_smul {ρ : Pt E g → ℂ} {s : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hρ : DifferentiableAt ℝ ρ P) (hs : DifferentiableAt ℝ s P) :
    dbarV (fun Q => ρ Q • s Q) P = ρ P • dbarV s P +
      ∑ a, d01 ρ P (vert E a) • wedge (dzb n a) (s P) := by sorry
