-- Prove2me | Theorems.hex_6d.hex_a8.Thm_GlobalTheory_T_exists_holomorphic_local_inverse_of_injOn
-- name    : GlobalTheory.T.exists_holomorphic_local_inverse_of_injOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T12:29:22.654223+00:00
-- url     : https://prove2.me/theorems/6da8c6cc-7a7f-490f-bdaa-5ad3837206e5
-- title:
--   T: exists holomorphic local inverse of inj On
-- statement:
--   The T construction uses the exists holomorphic local inverse of inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicLocalInverseOfInjOnStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicLocalInverseOfInjOnStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLocalInverseOfInjOn
import Mathlib
import Definitions.hex_f5.hex_ca.Def_ReciprocityTheory_L2DbarEstimates_IsLocalHomeomorph
import Definitions.hex_79.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotInjOnOfFderivEqZero
import Definitions.hex_69.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLocalInverseOfInjOnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open ReciprocityTheory.L2DbarEstimates (V)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_holomorphic_local_inverse_of_injOn : ∀ (n : ℕ) (W : Set (V n)) (g : V n → V n) (a : V n), IsOpen W → a ∈ W → DifferentiableOn ℂ g W → Set.InjOn g W → ∃ h : V n → V n, ∀ᶠ u in 𝓝 (g a), h u ∈ W ∧ g (h u) = u ∧ DifferentiableAt ℂ h u := by sorry
