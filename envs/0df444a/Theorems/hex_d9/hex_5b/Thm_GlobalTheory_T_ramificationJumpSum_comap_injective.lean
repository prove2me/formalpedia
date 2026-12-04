-- Prove2me | Theorems.hex_d9.hex_5b.Thm_GlobalTheory_T_ramificationJumpSum_comap_injective
-- name    : GlobalTheory.T.ramificationJumpSum_comap_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:29.644483+00:00
-- url     : https://prove2.me/theorems/d95b2136-8782-5584-b7c4-070f0f61471e
-- title:
--   T: ramification Jump Sum comap injective
-- statement:
--   The T construction uses the ramification Jump Sum comap injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumComapInjectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumComapInjectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumComapInjective
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_5d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumComapInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ramificationJumpSum_comap_injective : ∀ (G G' : Type) [Group G] [Group G'] (j : G' →* G) (R : ℕ → Subgroup G) (B : Subgroup G), Function.Injective j → jumpSum (fun t => (R t).comap j) ⊤ (B.comap j) = jumpSum R j.range B := by sorry
