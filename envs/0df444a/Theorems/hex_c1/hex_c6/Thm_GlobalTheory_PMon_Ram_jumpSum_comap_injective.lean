-- Prove2me | Theorems.hex_c1.hex_c6.Thm_GlobalTheory_PMon_Ram_jumpSum_comap_injective
-- name    : GlobalTheory.PMon.Ram.jumpSum_comap_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:42:47.307293+00:00
-- url     : https://prove2.me/theorems/c1c69aee-69a2-53c2-8985-958e7c218ee4
-- title:
--   Ram: jump Sum comap injective
-- statement:
--   The Ram construction uses the jump Sum comap injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumComapInjective.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumComapInjective.lean#L8-L27

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumComapInjective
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

theorem GlobalTheory.PMon.Ram.jumpSum_comap_injective :
    ∀ (G G' : Type) [Group G] [Group G'] (j : G' →* G) (R : ℕ → Subgroup G) (B : Subgroup G), Function.Injective j →
      jumpSum (fun t => (R t).comap j) ⊤ (B.comap j) = jumpSum R j.range B := by sorry
