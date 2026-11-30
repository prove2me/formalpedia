-- Prove2me | Theorems.hex_6f.hex_2e.Thm_GlobalTheory_ThLift_gamma1_inf_le
-- name    : GlobalTheory.ThLift.gamma1_inf_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:47:23.559256+00:00
-- url     : https://prove2.me/theorems/6f2eb3f2-271c-4dc1-adb4-664188851cc0
-- title:
--   Th Lift: gamma1 inf le
-- statement:
--   The Th Lift construction uses the gamma1 inf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L149-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L149-L162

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

theorem GlobalTheory.ThLift.gamma1_inf_le : ∀ (N L : ℕ), Nat.Coprime N L →
    CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma L ≤ CongruenceSubgroup.Gamma1 (N * L) := by sorry
