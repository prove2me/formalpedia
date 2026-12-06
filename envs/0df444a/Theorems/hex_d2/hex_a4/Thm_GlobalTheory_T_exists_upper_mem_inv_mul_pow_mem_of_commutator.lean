-- Prove2me | Theorems.hex_d2.hex_a4.Thm_GlobalTheory_T_exists_upper_mem_inv_mul_pow_mem_of_commutator
-- name    : GlobalTheory.T.exists_upper_mem_inv_mul_pow_mem_of_commutator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:08:48.533222+00:00
-- url     : https://prove2.me/theorems/d2a4c605-0739-513f-be4a-08ec30cc34c3
-- title:
--   T: exists upper mem inv mul pow mem of commutator
-- statement:
--   The T construction uses the exists upper mem inv mul pow mem of commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMemUpperModCommutatorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMemUpperModCommutatorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_36.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperModCommutator
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_f2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperModCommutatorStatement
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

theorem GlobalTheory.T.exists_upper_mem_inv_mul_pow_mem_of_commutator : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p e : ℕ) (v : ℝ) (C : Subgroup (L ≃ₐ[F] L)), (∀ σ τ : L ≃ₐ[F] L, σ * τ * σ⁻¹ * τ⁻¹ ∈ C) → 0 ≤ v → OrdIs F p e → ∀ σ ∈ upperRamificationGroup F L v, ∃ τ ∈ upperRamificationGroup F L (min (2 * v) (v + e)), τ⁻¹ * σ ^ p ∈ C := by sorry
