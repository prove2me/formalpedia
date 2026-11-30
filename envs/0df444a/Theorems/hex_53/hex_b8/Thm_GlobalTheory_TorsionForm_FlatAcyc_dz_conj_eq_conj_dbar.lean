-- Prove2me | Theorems.hex_53.hex_b8.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_conj_eq_conj_dbar
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dz_conj_eq_conj_dbar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:35:49.824009+00:00
-- url     : https://prove2.me/theorems/53b8fb8f-8426-4f8b-9565-c1daa1cdc542
-- title:
--   Flat Acyc: dz conj eq conj dbar
-- statement:
--   The Flat Acyc construction uses the dz conj eq conj dbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L218-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L218-L225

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

theorem GlobalTheory.TorsionForm.FlatAcyc.dz_conj_eq_conj_dbar {φ : V → ℂ} {P : V} (hφ : DifferentiableAt ℝ φ P) (v : V) :
    d10 (fun Q => (starRingEnd ℂ) (φ Q)) P v = (starRingEnd ℂ) (d01 φ P v) := by sorry
