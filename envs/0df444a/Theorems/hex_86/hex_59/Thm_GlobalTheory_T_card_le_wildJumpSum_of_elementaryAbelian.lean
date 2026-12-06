-- Prove2me | Theorems.hex_86.hex_59.Thm_GlobalTheory_T_card_le_wildJumpSum_of_elementaryAbelian
-- name    : GlobalTheory.T.card_le_wildJumpSum_of_elementaryAbelian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:03:32.287255+00:00
-- url     : https://prove2.me/theorems/86597b16-2145-5495-9fac-54d20533c39a
-- title:
--   T: card le wild Jump Sum of elementary Abelian
-- statement:
--   The T construction uses the card le wild Jump Sum of elementary Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeWildJumpSumOfElementaryAbelianStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeWildJumpSumOfElementaryAbelianStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeWildJumpSumOfElementaryAbelian
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeWildJumpSumOfElementaryAbelianStatement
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

theorem GlobalTheory.T.card_le_wildJumpSum_of_elementaryAbelian : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E : ℕ) (A B : Subgroup (L ≃ₐ[K] L)), p.Prime → 0 < E → A ≤ lowerRamificationGroup K L 0 → OrdIs L p E → (∀ σ ∈ A, ∀ τ ∈ A, σ * τ * σ⁻¹ * τ⁻¹ ∈ B) → (∀ σ ∈ A, σ ^ p ∈ B) → ¬ A ≤ B → Nat.card ↥A ≤ jumpSum (wild K L) A B := by sorry
