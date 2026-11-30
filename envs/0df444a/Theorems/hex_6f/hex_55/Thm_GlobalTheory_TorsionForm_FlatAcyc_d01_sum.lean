-- Prove2me | Theorems.hex_6f.hex_55.Thm_GlobalTheory_TorsionForm_FlatAcyc_d01_sum
-- name    : GlobalTheory.TorsionForm.FlatAcyc.d01_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:50:07.558939+00:00
-- url     : https://prove2.me/theorems/6f553d3e-fc0e-4ccf-83ab-a7f4c470941a
-- title:
--   Flat Acyc: d01 sum
-- statement:
--   The Flat Acyc construction uses the d01 sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L138-L142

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

theorem GlobalTheory.TorsionForm.FlatAcyc.d01_sum {m : ℕ} {ι : Type} (s : Finset ι) {F : ι → V → Ext m} {P : V}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) P) (v : V) :
    d01 (fun Q => ∑ i ∈ s, F i Q) P v = ∑ i ∈ s, d01 (F i) P v := by sorry
