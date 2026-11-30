-- Prove2me | Theorems.hex_d9.hex_5d.Thm_GlobalTheory_ThLift_exists_central
-- name    : GlobalTheory.ThLift.exists_central
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:47:14.555883+00:00
-- url     : https://prove2.me/theorems/d95dbfad-954b-415c-890a-0dc1c46b0644
-- title:
--   Th Lift: exists central
-- statement:
--   The Th Lift construction uses the exists central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L280-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L280-L322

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

theorem GlobalTheory.ThLift.exists_central : ∀ (N l n M : ℕ), l.Prime → ¬ l ∣ N → 1 ≤ n → 0 < M → N * l ^ n ∣ M →
    ∃ z : SL(2, ℤ), z ∈ CongruenceSubgroup.Gamma1 N ∧ z ∈ CongruenceSubgroup.Gamma0 l ∧
      -z ∈ CongruenceSubgroup.Gamma (l ^ n) ∧ ((en z 0 0 : ℤ) : ZMod (l ^ n)) = -1 ∧ ((en z 1 0 : ℤ) : ZMod (l ^ n)) = 0 ∧
      ∀ γ : SL(2, ℤ), z * γ * z⁻¹ * γ⁻¹ ∈ CongruenceSubgroup.Gamma M := by sorry
