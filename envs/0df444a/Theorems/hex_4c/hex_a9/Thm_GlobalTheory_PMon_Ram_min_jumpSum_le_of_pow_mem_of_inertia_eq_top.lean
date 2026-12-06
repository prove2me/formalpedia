-- Prove2me | Theorems.hex_4c.hex_a9.Thm_GlobalTheory_PMon_Ram_min_jumpSum_le_of_pow_mem_of_inertia_eq_top
-- name    : GlobalTheory.PMon.Ram.min_jumpSum_le_of_pow_mem_of_inertia_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:34.009102+00:00
-- url     : https://prove2.me/theorems/4ca96f4b-afe8-5c4d-87c5-fc6b9e68f0ea
-- title:
--   Ram: min jump Sum le of pow mem of inertia eq top
-- statement:
--   The Ram construction uses the min jump Sum le of pow mem of inertia eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MinJumpSumLeOfPowMemOfInertiaEqTop.lean#L12-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MinJumpSumLeOfPowMemOfInertiaEqTop.lean#L12-L49

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_f2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperModCommutatorStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulLeJumpSumOfMemUpperRamificationNotMemStatement
import Definitions.hex_ea.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemUpperRamificationGroupJumpSumNotMemStatement
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtensionStatement
import Definitions.hex_a9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MinJumpSumLeOfPowMemOfInertiaEqTop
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

theorem GlobalTheory.PMon.Ram.min_jumpSum_le_of_pow_mem_of_inertia_eq_top : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E : ℕ) (B C : Subgroup (L ≃ₐ[F] L)), lowerRamificationGroup F L 0 = ⊤ → OrdIs L p E → (∀ σ τ : L ≃ₐ[F] L, σ * τ * σ⁻¹ * τ⁻¹ ∈ C) → (∀ σ : L ≃ₐ[F] L, σ ^ p ∈ C → σ ∈ B) → min (2 * jumpSum (wild F L) ⊤ B) (jumpSum (wild F L) ⊤ B + E) ≤ jumpSum (wild F L) ⊤ C := by sorry
