-- Prove2me | Theorems.hex_ac.hex_69.Thm_GlobalTheory_T_upperRamificationGroup_one_eq_top_of_exponent_prime
-- name    : GlobalTheory.T.upperRamificationGroup_one_eq_top_of_exponent_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:31.958636+00:00
-- url     : https://prove2.me/theorems/ac69a336-79ca-59a8-850c-b381dfd9f491
-- title:
--   T: upper Ramification Group one eq top of exponent prime
-- statement:
--   The T construction uses the upper Ramification Group one eq top of exponent prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperRamificationGroupOneEqTopOfExponentPrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperRamificationGroupOneEqTopOfExponentPrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperRamificationGroupOneEqTopOfExponentPrime
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperRamificationGroupOneEqTopOfExponentPrimeStatement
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

theorem GlobalTheory.T.upperRamificationGroup_one_eq_top_of_exponent_prime : ∀ (F M : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra F M] [ValuativeExtension F M] [FiniteDimensional F M] [IsGalois F M] (p e : ℕ), p.Prime → 0 < e → OrdIs F p e → upperRamificationGroup F M 0 = ⊤ → (∀ σ : M ≃ₐ[F] M, σ ^ p = 1) → upperRamificationGroup F M 1 = ⊤ := by sorry
