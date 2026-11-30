-- Prove2me | Theorems.hex_89.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add
-- name    : GlobalTheory.TorsionForm.Pullback.superconn_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:40:51.955844+00:00
-- url     : https://prove2.me/theorems/89c4eafa-a96f-4f1f-98da-3089004afc39
-- title:
--   Pullback: superconn add
-- statement:
--   The Pullback construction uses the superconn add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L209-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L209-L214

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {s t : Pt E g → Ext (n + n + g)} {P : Pt E g}

theorem GlobalTheory.TorsionForm.Pullback.superconn_add (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (hs : DifferentiableAt ℝ s P) (ht : DifferentiableAt ℝ t P) :
    superconn τ h β u (fun Q => s Q + t Q) P = superconn τ h β u s P + superconn τ h β u t P := by sorry
