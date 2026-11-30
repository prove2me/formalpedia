-- Prove2me | Theorems.hex_52.hex_53.Thm_P2M_GlobalTheory_TorsionForm_FlatAcyc_d10_finset_sum__cf068de4f336
-- name    : P2M_GlobalTheory_TorsionForm_FlatAcyc_d10_finset_sum__cf068de4f336
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:50:31.130323+00:00
-- url     : https://prove2.me/theorems/52531c0d-ac9c-5817-a38b-a89179183397
-- title:
--   P2 M Global Theory Torsion Form Flat Acyc d10 finset sum  cf068de4f336: P2 M Global Theory Torsion Form Flat Acyc d10 finset sum  cf068de4f336
-- statement:
--   The P2 M Global Theory Torsion Form Flat Acyc d10 finset sum  cf068de4f336 construction uses the P2 M Global Theory Torsion Form Flat Acyc d10 finset sum  cf068de4f336 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L144-L148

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

theorem P2M_GlobalTheory_TorsionForm_FlatAcyc_d10_finset_sum__cf068de4f336 {m : ℕ} {ι : Type} (s : Finset ι) {F : ι → V → Ext m} {P : V}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) P) (v : V) :
    d10 (fun Q => ∑ i ∈ s, F i Q) P v = ∑ i ∈ s, d10 (F i) P v := by sorry

alias «GlobalTheory».«TorsionForm».«FlatAcyc».«d10_finset_sum'» := P2M_GlobalTheory_TorsionForm_FlatAcyc_d10_finset_sum__cf068de4f336
