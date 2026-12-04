-- Prove2me | Theorems.hex_73.hex_21.Thm_GlobalTheory_PMon_Ram_jumpSum_support_subset
-- name    : GlobalTheory.PMon.Ram.jumpSum_support_subset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:23.962503+00:00
-- url     : https://prove2.me/theorems/7321960e-0c5a-506a-b028-564fee4435fe
-- title:
--   Ram: jump Sum support subset
-- statement:
--   The Ram construction uses the jump Sum support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumLeAdd.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumLeAdd.lean#L8-L19

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumLeAdd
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

theorem GlobalTheory.PMon.Ram.jumpSum_support_subset {G : Type} [Group G] (R : ℕ → Subgroup G) (A B : Subgroup G) (hR : Antitone R)
    (m : ℕ) (hm : R m = ⊥) :
    Function.support (fun t : ℕ => by classical exact if A ⊓ R t ≤ B then 0 else Nat.card ↥(A ⊓ R t)) ⊆
      ↑(Finset.range m) := by sorry
