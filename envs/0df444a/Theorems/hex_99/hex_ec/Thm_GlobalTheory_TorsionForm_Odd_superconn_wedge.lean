-- Prove2me | Theorems.hex_99.hex_ec.Thm_GlobalTheory_TorsionForm_Odd_superconn_wedge
-- name    : GlobalTheory.TorsionForm.Odd.superconn_wedge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:35:03.619433+00:00
-- url     : https://prove2.me/theorems/99ec3501-18fc-5eda-b280-d7ab5fe8f6f4
-- title:
--   Odd: superconn wedge
-- statement:
--   The Odd construction uses the superconn wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L105-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnWedgeAnticomm.lean#L105-L123

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Odd.superconn_wedge (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (u : ℝ) (k : Fin (n + n)) {σ : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hσ : DifferentiableAt ℝ σ P) :
    superconn τ h β u (fun Q => wedge (k.castAdd g) (σ Q)) P =
      -wedge (k.castAdd g) (superconn τ h β u σ P) := by sorry
