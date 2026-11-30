-- Prove2me | Theorems.hex_94.hex_4c.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_eq_zero_of_holomorphic
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dbar_eq_zero_of_holomorphic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:35:32.853715+00:00
-- url     : https://prove2.me/theorems/944ca955-06ff-43dd-bbd4-237f6c2e4ccf
-- title:
--   Flat Acyc: dbar eq zero of holomorphic
-- statement:
--   The Flat Acyc construction uses the dbar eq zero of holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L242-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L242-L246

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

theorem GlobalTheory.TorsionForm.FlatAcyc.dbar_eq_zero_of_holomorphic {g : ℕ} {φ : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hφ : DifferentiableAt ℂ φ z) (v : Fin g → ℂ) : d01 φ z v = 0 := by sorry
