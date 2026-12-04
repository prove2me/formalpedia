-- Prove2me | Theorems.hex_a8.hex_b7.Thm_GlobalTheory_PMon_Ram_jumpSum_eq_sum_range
-- name    : GlobalTheory.PMon.Ram.jumpSum_eq_sum_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:44.32317+00:00
-- url     : https://prove2.me/theorems/a8b7ac2b-ab23-5cd9-9993-ff89bb6aa67c
-- title:
--   Ram: jump Sum eq sum range
-- statement:
--   The Ram construction uses the jump Sum eq sum range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumEqSumRange.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumEqSumRange.lean#L8-L20

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_d3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumEqSumRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.jumpSum_eq_sum_range : ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B : Subgroup G) (n : ℕ), Antitone R →
    (∀ t, t < n ↔ ¬ A ⊓ R t ≤ B) → jumpSum R A B = ∑ t ∈ Finset.range n, Nat.card ↥(A ⊓ R t) := by sorry
