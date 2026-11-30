-- Prove2me | Theorems.hex_95.hex_c7.Thm_GlobalTheory_T_cyclic_generators_invariant_top
-- name    : GlobalTheory.T.cyclic_generators_invariant_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:04:05.827885+00:00
-- url     : https://prove2.me/theorems/95c7240e-8e6b-5784-adfd-f39c724a3e87
-- title:
--   T: cyclic generators invariant top
-- statement:
--   The T construction uses the cyclic generators invariant top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclicGeneratorsInvariantTopStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CyclicGeneratorsInvariantTopStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclicGeneratorsInvariantTop
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_ca.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclicGeneratorsInvariantTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cyclic_generators_invariant_top : ∀ (k : Type) [Field k] [IsAlgClosed k] (n e N : ℕ) (t T : Matrix (Fin n) (Fin n) k) (h : Polynomial k), 0 < e → h.Monic → h.Separable → t * T = T * t → t ^ e = 0 → (∀ x, t *ᵥ x = 0 → ∃ y, x = t ^ (e - 1) *ᵥ y) → (∀ x, ∃ y, Polynomial.aeval T h *ᵥ x = t *ᵥ y) → T.charpoly = h ^ (e * N) → ∃ x : Fin N → Fin n → k, ∀ U : Submodule k (Fin n → k), (∀ i, x i ∈ U) → (∀ z ∈ U, t *ᵥ z ∈ U) → (∀ z ∈ U, T *ᵥ z ∈ U) → U = ⊤ := by sorry
