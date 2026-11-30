-- Prove2me | Theorems.hex_57.hex_66.Thm_GlobalTheory_TorsionForm_Gauge_dbarAdj_smul
-- name    : GlobalTheory.TorsionForm.Gauge.dbarAdj_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:13.597226+00:00
-- url     : https://prove2.me/theorems/5766733d-08f7-42fa-8191-27144467b94f
-- title:
--   Gauge: dbar Adj smul
-- statement:
--   The Gauge construction uses the dbar Adj smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L63-L73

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

theorem GlobalTheory.TorsionForm.Gauge.dbarAdj_smul (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
    {ρ : Pt E g → ℂ} {s : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hρ : DifferentiableAt ℝ ρ P) (hs : DifferentiableAt ℝ s P) :
    dbarAdj τ h (fun Q => ρ Q • s Q) P = ρ P • dbarAdj τ h s P -
      ∑ a, ∑ c, (2 * imPart τ P.1 a c * d10 ρ P (vert E a)) • contr (dzb n c) (s P) := by sorry
