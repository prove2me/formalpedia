-- Prove2me | Theorems.hex_88.hex_f1.Thm_GlobalTheory_ThLift_exists_uniform_level
-- name    : GlobalTheory.ThLift.exists_uniform_level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:47:18.757737+00:00
-- url     : https://prove2.me/theorems/88f13603-f616-457c-b1be-dcac96070a05
-- title:
--   Th Lift: exists uniform level
-- statement:
--   The Th Lift construction uses the exists uniform level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L201-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L201-L227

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

theorem GlobalTheory.ThLift.exists_uniform_level : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (H : Subgroup SL(2, ℤ)) (m D : ℕ), 0 < D →
    ∀ f : X.K, (∀ γ ∈ H, ∃ h : X.K, X.sl (ofSL γ) f = f * h ^ m) →
    ∃ M : ℕ, 0 < M ∧ D ∣ M ∧ (∀ ρ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL ρ) f = f) ∧
      ∀ γ ∈ H, ∃ h : X.K, (∀ ρ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL ρ) h = h) ∧ X.sl (ofSL γ) f = f * h ^ m := by sorry
