-- Prove2me | Theorems.hex_a3.hex_ae.Thm_GlobalTheory_T_localization_tensor_map_injective_coker_killed
-- name    : GlobalTheory.T.localization_tensor_map_injective_coker_killed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:31:59.990741+00:00
-- url     : https://prove2.me/theorems/a3aed76b-263b-4d62-b831-b10df7704c2c
-- title:
--   T: localization tensor map injective coker killed
-- statement:
--   The T construction uses the localization tensor map injective coker killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationTensorMapInjectiveCokerKilledStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationTensorMapInjectiveCokerKilledStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationTensorMapInjectiveCokerKilled
import Mathlib
import Definitions.hex_ec.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationTensorMapInjectiveCokerKilledStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localization_tensor_map_injective_coker_killed : ∀ (R A B : Type) [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (p : Ideal R) [p.IsPrime] (ψ : A →ₐ[R] B), Function.Injective ψ → ∀ s : R, s ≠ 0 → (∀ b : B, s • b ∈ ψ.range) → Function.Injective (Algebra.TensorProduct.map (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p)) ψ) ∧ algebraMap R (Localization.AtPrime p) s ≠ 0 ∧ ∀ y : Localization.AtPrime p ⊗[R] B, algebraMap R (Localization.AtPrime p) s • y ∈ (Algebra.TensorProduct.map (AlgHom.id (Localization.AtPrime p) (Localization.AtPrime p)) ψ).range := by sorry
