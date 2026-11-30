-- Prove2me | Theorems.hex_a4.hex_58.Thm_GlobalTheory_NormSystemVanishing_sum_mem_of_orbit_sums
-- name    : GlobalTheory.NormSystemVanishing.sum_mem_of_orbit_sums
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:43:25.479863+00:00
-- url     : https://prove2.me/theorems/a4587e5c-4a0c-5887-969f-7d20298dab88
-- title:
--   Norm System Vanishing: sum mem of orbit sums
-- statement:
--   The Norm System Vanishing construction uses the sum mem of orbit sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormCompatibleSystemFrobeniusEqZero.lean#L6-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormCompatibleSystemFrobeniusEqZero.lean#L6-L43

import Mathlib
import Definitions.hex_01.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormCompatibleSystemFrobeniusEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.NormSystemVanishing

theorem GlobalTheory.NormSystemVanishing.sum_mem_of_orbit_sums {G H : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] (P : AddSubgroup H) (u : G) (f : G → H) (S : Finset G)
    (hS : ∀ g ∈ S, g * u ∈ S)
    (hP : ∀ g, ∑ j ∈ Finset.range (orderOf u), f (g * u ^ j) ∈ P) :
    ∑ g ∈ S, f g ∈ P := by sorry
