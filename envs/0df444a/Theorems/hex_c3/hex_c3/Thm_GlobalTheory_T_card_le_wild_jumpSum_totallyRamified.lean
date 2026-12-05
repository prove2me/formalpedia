-- Prove2me | Theorems.hex_c3.hex_c3.Thm_GlobalTheory_T_card_le_wild_jumpSum_totallyRamified
-- name    : GlobalTheory.T.card_le_wild_jumpSum_totallyRamified
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:25:12.299663+00:00
-- url     : https://prove2.me/theorems/c3c36565-1c38-5a53-9745-0aad516d19e9
-- title:
--   T: card le wild jump Sum totally Ramified
-- statement:
--   The T construction uses the card le wild jump Sum totally Ramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeWildJumpSumTotallyRamifiedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeWildJumpSumTotallyRamifiedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_12.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeWildJumpSumTotallyRamified
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeWildJumpSumTotallyRamifiedStatement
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

theorem GlobalTheory.T.card_le_wild_jumpSum_totallyRamified : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E : ℕ) (B : Subgroup (L ≃ₐ[F] L)), p.Prime → 0 < E → lowerRamificationGroup F L 0 = ⊤ → OrdIs L p E → (∀ σ τ : L ≃ₐ[F] L, σ * τ * σ⁻¹ * τ⁻¹ ∈ B) → (∀ σ : L ≃ₐ[F] L, σ ^ p ∈ B) → B ≠ ⊤ → Nat.card (L ≃ₐ[F] L) ≤ jumpSum (wild F L) ⊤ B := by sorry
