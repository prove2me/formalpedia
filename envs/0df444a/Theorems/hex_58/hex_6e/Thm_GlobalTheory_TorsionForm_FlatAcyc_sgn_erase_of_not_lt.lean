-- Prove2me | Theorems.hex_58.hex_6e.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_erase_of_not_lt
-- name    : GlobalTheory.TorsionForm.FlatAcyc.sgn_erase_of_not_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:29:42.193126+00:00
-- url     : https://prove2.me/theorems/586e91ec-b444-429f-8e2a-997026baa925
-- title:
--   Flat Acyc: sgn erase of not lt
-- statement:
--   The Flat Acyc construction uses the sgn erase of not lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L19-L27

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

theorem GlobalTheory.TorsionForm.FlatAcyc.sgn_erase_of_not_lt {m : ℕ} {i j : Fin m} {S : Finset (Fin m)} (hij : ¬ i < j) :
    sgn j (S.erase i) = sgn j S := by sorry
