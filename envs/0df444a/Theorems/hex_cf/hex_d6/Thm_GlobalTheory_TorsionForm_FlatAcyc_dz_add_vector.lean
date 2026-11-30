-- Prove2me | Theorems.hex_cf.hex_d6.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_add_vector
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dz_add_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:35:12.091643+00:00
-- url     : https://prove2.me/theorems/cfd607dd-36b6-5d76-8736-857ec4d5857c
-- title:
--   Flat Acyc: dz add vector
-- statement:
--   The Flat Acyc construction uses the dz add vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L132-L136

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

theorem GlobalTheory.TorsionForm.FlatAcyc.dz_add_vector {m : ℕ} {F G : V → Ext m} {P : V} (hF : DifferentiableAt ℝ F P)
    (hG : DifferentiableAt ℝ G P) (v : V) :
    d10 (fun Q => F Q + G Q) P v = d10 F P v + d10 G P v := by sorry
