-- Prove2me | Theorems.hex_b5.hex_f5.Thm_GlobalTheory_VolBr_finrank_span_finset_le_of_indep
-- name    : GlobalTheory.VolBr.finrank_span_finset_le_of_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:13:45.245666+00:00
-- url     : https://prove2.me/theorems/b5f59cc7-3e48-57cb-8793-f5d16be7842e
-- title:
--   Vol Br: finrank span finset le of indep
-- statement:
--   The Vol Br construction uses the finrank span finset le of indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallLePowMulSmaller.lean#L11-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EncardSeminormBallLePowMulSmaller.lean#L11-L57

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_bd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSeminormBallLePowMulSmaller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.VolBr
set_option autoImplicit false
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.finrank_span_finset_le_of_indep {G : Type} [AddCommGroup G] [IsAddTorsionFree G] (T : Finset G) (r : ℕ)
    (hr : ∀ (n : ℕ) (e : Fin n → G), LinearIndependent ℤ e → (∀ j, e j ∈ (T : Set G)) → n ≤ r) :
    Module.finrank ℤ (Submodule.span ℤ (T : Set G)) ≤ r := by sorry
