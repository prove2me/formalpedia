-- Prove2me | Theorems.hex_c2.hex_dc.Thm_GlobalTheory_exists_add_mul_notMem_of_maximal_ge
-- name    : GlobalTheory.exists_add_mul_notMem_of_maximal_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:39:05.309971+00:00
-- url     : https://prove2.me/theorems/c2dc78b8-b728-413f-89b8-6dfa1433f7a0
-- title:
--   Global Theory: exists add mul not Mem of maximal ge
-- statement:
--   The Global Theory construction uses the exists add mul not Mem of maximal ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnimodularLiftOfUnimodularMod.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnimodularLiftOfUnimodularMod.lean#L7-L35

import Mathlib
import Definitions.hex_7c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularLiftOfUnimodularMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.exists_add_mul_notMem_of_maximal_ge {R : Type*} [CommRing R] [IsDedekindDomain R]
    (J : Ideal R) (hJ : J ≠ 0) (n x : R)
    (h : ∀ p : Ideal R, p.IsMaximal → J ≤ p → n ∈ p → x ∉ p) :
    ∃ s : R, ∀ p : Ideal R, p.IsMaximal → J ≤ p → x + n * s ∉ p := by sorry
