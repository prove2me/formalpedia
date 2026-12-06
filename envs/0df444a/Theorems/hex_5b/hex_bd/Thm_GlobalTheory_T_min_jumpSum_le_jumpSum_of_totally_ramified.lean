-- Prove2me | Theorems.hex_5b.hex_bd.Thm_GlobalTheory_T_min_jumpSum_le_jumpSum_of_totally_ramified
-- name    : GlobalTheory.T.min_jumpSum_le_jumpSum_of_totally_ramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:07:05.75438+00:00
-- url     : https://prove2.me/theorems/5bbd8163-9507-5264-80c4-1e415aa64afa
-- title:
--   T: min jump Sum le jump Sum of totally ramified
-- statement:
--   The T construction uses the min jump Sum le jump Sum of totally ramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MinJumpSumLeOfPowMemOfInertiaEqTopStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MinJumpSumLeOfPowMemOfInertiaEqTopStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinJumpSumLeOfPowMemOfInertiaEqTop
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_70.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinJumpSumLeOfPowMemOfInertiaEqTopStatement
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

theorem GlobalTheory.T.min_jumpSum_le_jumpSum_of_totally_ramified : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E : ℕ) (B C : Subgroup (L ≃ₐ[F] L)), lowerRamificationGroup F L 0 = ⊤ → OrdIs L p E → (∀ σ τ : L ≃ₐ[F] L, σ * τ * σ⁻¹ * τ⁻¹ ∈ C) → (∀ σ : L ≃ₐ[F] L, σ ^ p ∈ C → σ ∈ B) → min (2 * jumpSum (wild F L) ⊤ B) (jumpSum (wild F L) ⊤ B + E) ≤ jumpSum (wild F L) ⊤ C := by sorry
