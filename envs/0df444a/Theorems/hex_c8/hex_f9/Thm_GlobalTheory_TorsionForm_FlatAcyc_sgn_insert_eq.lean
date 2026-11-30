-- Prove2me | Theorems.hex_c8.hex_f9.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_insert_eq
-- name    : GlobalTheory.TorsionForm.FlatAcyc.sgn_insert_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:29:21.310572+00:00
-- url     : https://prove2.me/theorems/c8f97adc-4d72-4550-abaf-254360144291
-- title:
--   Flat Acyc: sgn insert eq
-- statement:
--   The Flat Acyc construction uses the sgn insert eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L35-L42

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

theorem GlobalTheory.TorsionForm.FlatAcyc.sgn_insert_eq {m : ℕ} {i j : Fin m} {S : Finset (Fin m)} (hi : i ∉ S) :
    sgn j (insert i S) = if i < j then -sgn j S else sgn j S := by sorry
