-- Prove2me | Theorems.hex_d1.hex_ea.Thm_GlobalTheory_pow_mem_iff_even_of_index_two_notMem
-- name    : GlobalTheory.pow_mem_iff_even_of_index_two_notMem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:53:28.13263+00:00
-- url     : https://prove2.me/theorems/d1ea5f7c-9da3-5c04-9f13-1b1d9d642cf2
-- title:
--   Global Theory: pow mem iff even of index two not Mem
-- statement:
--   The Global Theory construction uses the pow mem iff even of index two not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CosetDecompositionEvenOrder.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CosetDecompositionEvenOrder.lean#L7-L13

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_f1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CosetDecompositionEvenOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.pow_mem_iff_even_of_index_two_notMem {G : Type} [Group G] (H : Subgroup G) (hH : H.index = 2)
    (a : G) (ha : a ∉ H) (k : ℕ) : a ^ k ∈ H ↔ Even k := by sorry
