-- Prove2me | Theorems.hex_6b.hex_a0.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_mul_erase
-- name    : GlobalTheory.TorsionForm.FlatAcyc.sgn_mul_erase
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:33:56.194559+00:00
-- url     : https://prove2.me/theorems/6ba0e812-7532-4d45-8cbd-3ad4dff9875c
-- title:
--   Flat Acyc: sgn mul erase
-- statement:
--   The Flat Acyc construction uses the sgn mul erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L29-L33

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

theorem GlobalTheory.TorsionForm.FlatAcyc.sgn_mul_erase {m : ℕ} {i j : Fin m} {S : Finset (Fin m)} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) : sgn i S * sgn j (S.erase i) = -(sgn j S * sgn i (S.erase j)) := by sorry
