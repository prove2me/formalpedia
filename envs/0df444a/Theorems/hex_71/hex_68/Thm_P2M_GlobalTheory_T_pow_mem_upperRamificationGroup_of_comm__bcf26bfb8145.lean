-- Prove2me | Theorems.hex_71.hex_68.Thm_P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_of_comm__bcf26bfb8145
-- name    : P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_of_comm__bcf26bfb8145
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:56.447048+00:00
-- url     : https://prove2.me/theorems/7168e23d-9650-5606-945b-43f75819305d
-- title:
--   P2 M Global Theory T pow mem upper Ramification Group of comm  bcf26bfb8145: P2 M Global Theory T pow mem upper Ramification Group of comm  bcf26bfb8145
-- statement:
--   The P2 M Global Theory T pow mem upper Ramification Group of comm  bcf26bfb8145 construction uses the P2 M Global Theory T pow mem upper Ramification Group of comm  bcf26bfb8145 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMemUpperRamificationGroupOfCommStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMemUpperRamificationGroupOfCommStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperRamificationGroupOfComm
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMemUpperRamificationGroupOfCommStatement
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

theorem P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_of_comm__bcf26bfb8145 : ∀ (F M : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra F M] [ValuativeExtension F M] [FiniteDimensional F M] [IsGalois F M] (p e : ℕ) (v : ℝ), (∀ σ τ : M ≃ₐ[F] M, σ * τ = τ * σ) → 0 ≤ v → OrdIs F p e → ∀ σ ∈ upperRamificationGroup F M v, σ ^ p ∈ upperRamificationGroup F M (min (2 * v) (v + e)) := by sorry

alias «GlobalTheory».«T».«pow_mem_upperRamificationGroup_of_comm'» := P2M_GlobalTheory_T_pow_mem_upperRamificationGroup_of_comm__bcf26bfb8145
