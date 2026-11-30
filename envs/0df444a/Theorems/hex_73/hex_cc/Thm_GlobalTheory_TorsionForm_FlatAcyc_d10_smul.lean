-- Prove2me | Theorems.hex_73.hex_cc.Thm_GlobalTheory_TorsionForm_FlatAcyc_d10_smul
-- name    : GlobalTheory.TorsionForm.FlatAcyc.d10_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:47:24.593316+00:00
-- url     : https://prove2.me/theorems/73cc6833-d1fe-4bf0-9308-2ed73adaf063
-- title:
--   Flat Acyc: d10 smul
-- statement:
--   The Flat Acyc construction uses the d10 smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L183-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L183-L188

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]

theorem GlobalTheory.TorsionForm.FlatAcyc.d10_smul {m : ℕ} {φ : V → ℂ} {F : V → Ext m} {P : V} (hφ : DifferentiableAt ℝ φ P)
    (hF : DifferentiableAt ℝ F P) (v : V) :
    d10 (fun Q => φ Q • F Q) P v = d10 φ P v • F P + φ P • d10 F P v := by sorry
