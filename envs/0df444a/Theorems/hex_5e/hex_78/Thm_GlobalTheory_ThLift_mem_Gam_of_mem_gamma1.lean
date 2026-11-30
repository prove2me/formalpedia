-- Prove2me | Theorems.hex_5e.hex_78.Thm_GlobalTheory_ThLift_mem_Gam_of_mem_gamma1
-- name    : GlobalTheory.ThLift.mem_Gam_of_mem_gamma1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:47:18.32114+00:00
-- url     : https://prove2.me/theorems/5e7804bf-b59c-58fc-b645-2566f008f550
-- title:
--   Th Lift: mem Gam of mem gamma1
-- statement:
--   The Th Lift construction uses the mem Gam of mem gamma1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L176-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L176-L191

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift

theorem GlobalTheory.ThLift.mem_Gam_of_mem_gamma1 : ∀ (N l n : ℕ), 1 ≤ n → ∀ γ ∈ CongruenceSubgroup.Gamma1 (N * l ^ n),
    γ ∈ Gam N l ∧ ((en γ 0 0 : ℤ) : ZMod (l ^ n)) = 1 ∧ ((en γ 1 0 : ℤ) : ZMod (l ^ n)) = 0 := by sorry
