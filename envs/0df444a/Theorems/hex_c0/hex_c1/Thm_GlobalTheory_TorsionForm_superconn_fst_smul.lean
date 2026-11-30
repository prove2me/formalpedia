-- Prove2me | Theorems.hex_c0.hex_c1.Thm_GlobalTheory_TorsionForm_superconn_fst_smul
-- name    : GlobalTheory.TorsionForm.superconn_fst_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:47:10.271666+00:00
-- url     : https://prove2.me/theorems/c0c128f8-8b6d-4662-bc6b-4c0217d1ba8e
-- title:
--   Torsion Form: superconn fst smul
-- statement:
--   The Torsion Form construction uses the superconn fst smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean#L51-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnBaseSmulLeibniz.lean#L51-L74

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory.TorsionForm.Leibniz

theorem GlobalTheory.TorsionForm.superconn_fst_smul : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) {φ : E → ℂ}
    {σ : Pt E g → Ext (n + n + g)} {P : Pt E g}, DifferentiableAt ℝ φ P.1 → DifferentiableAt ℝ σ P →
    superconn τ h β u (fun Q => φ Q.1 • σ Q) P = φ P.1 • superconn τ h β u σ P + baseD β φ P.1 (σ P) := by sorry
