-- Prove2me | Theorems.hex_81.hex_9b.Thm_GlobalTheory_PMon_Ram_card_le_jumpSum_wild
-- name    : GlobalTheory.PMon.Ram.card_le_jumpSum_wild
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:19:59.179937+00:00
-- url     : https://prove2.me/theorems/819b8d1b-1c8b-5c2e-a34b-68fe05d73b6c
-- title:
--   Ram: card le jump Sum wild
-- statement:
--   The Ram construction uses the card le jump Sum wild property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeWildJumpSumOfElementaryAbelian.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeWildJumpSumOfElementaryAbelian.lean#L11-L50

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_16.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisGroupFixedFieldBaseChangeLocalFieldStatement
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeWildJumpSumTotallyRamifiedStatement
import Definitions.hex_5d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumComapInjectiveStatement
import Definitions.hex_5d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeWildJumpSumOfElementaryAbelian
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

theorem GlobalTheory.PMon.Ram.card_le_jumpSum_wild :
    ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E : ℕ) (A B : Subgroup (L ≃ₐ[K] L)), p.Prime → 0 < E → A ≤ lowerRamificationGroup K L 0 → OrdIs L p E → (∀ σ ∈ A, ∀ τ ∈ A, σ * τ * σ⁻¹ * τ⁻¹ ∈ B) → (∀ σ ∈ A, σ ^ p ∈ B) → ¬ A ≤ B → Nat.card ↥A ≤ jumpSum (wild K L) A B := by sorry
