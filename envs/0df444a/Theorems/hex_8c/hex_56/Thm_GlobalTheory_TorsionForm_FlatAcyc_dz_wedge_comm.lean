-- Prove2me | Theorems.hex_8c.hex_56.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_wedge_comm
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dz_wedge_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:35:25.052566+00:00
-- url     : https://prove2.me/theorems/8c56eea5-33e8-506b-a862-65f6f7823fd7
-- title:
--   Flat Acyc: dz wedge comm
-- statement:
--   The Flat Acyc construction uses the dz wedge comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L168-L170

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

theorem GlobalTheory.TorsionForm.FlatAcyc.dz_wedge_comm {m : ℕ} (i : Fin m) {F : V → Ext m} {P : V} (hF : DifferentiableAt ℝ F P) (v : V) :
    d10 (fun Q => wedge i (F Q)) P v = wedge i (d10 F P v) := by sorry
