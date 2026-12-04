-- Prove2me | Theorems.hex_79.hex_41.Thm_GlobalTheory_T_normalizedValuationOfPrime_of_galoisExtension
-- name    : GlobalTheory.T.normalizedValuationOfPrime_of_galoisExtension
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:05:30.979232+00:00
-- url     : https://prove2.me/theorems/7941353d-762b-5708-ac42-8d12492877fb
-- title:
--   T: normalized Valuation Of Prime of galois Extension
-- statement:
--   The T construction uses the normalized Valuation Of Prime of galois Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalizedValuationOfPrimeOfGaloisExtensionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalizedValuationOfPrimeOfGaloisExtensionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtension
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtensionStatement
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

theorem GlobalTheory.T.normalizedValuationOfPrime_of_galoisExtension : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E : ℕ), OrdIs L p E → ∃ e : ℕ, OrdIs F p e ∧ E = ramificationIndex F L * e ∧ ramificationIndex F L = Nat.card ↥(lowerRamificationGroup F L 0) := by sorry
