-- Prove2me | Theorems.hex_49.hex_e5.Thm_GlobalTheory_exists_pow_mul_app_eq_zero_near_of_represented
-- name    : GlobalTheory.exists_pow_mul_app_eq_zero_near_of_represented
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:03.421107+00:00
-- url     : https://prove2.me/theorems/49e516d8-62ee-4d0d-9f90-a9cda77d2412
-- title:
--   Global Theory: exists pow mul app eq zero near of represented
-- statement:
--   The Global Theory construction uses the exists pow mul app eq zero near of represented property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulAppEqZeroNearOfRepresented.lean#L26-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulAppEqZeroNearOfRepresented.lean#L26-L75

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulAppEqZeroNearOfRepresented
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open GlobalTheory

theorem GlobalTheory.exists_pow_mul_app_eq_zero_near_of_represented : ∀ (S : Scheme.{0}) (Φ : ∀ (T : Scheme.{0}), (T ⟶ S) → Prop), (∀ (T T' : Scheme.{0}) (t : T ⟶ S) (u : T' ⟶ T), Φ T t → Φ T' (u ≫ t)) → ∀ (U : S.Opens) (Z : Scheme.{0}) (i : Z ⟶ U), IsClosedImmersion i → (∀ (T : Scheme.{0}) (t : T ⟶ U), Φ T (t ≫ U.ι) ↔ ∃ z : T ⟶ Z, z ≫ i = t) → ∀ (W : S.Opens) (s c : Γ(S, W)), (∀ (T : Scheme.{0}) (t : T ⟶ S), Φ T t → (t.app (S.basicOpen s)).hom ((S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom c) = 0) → ∀ y : S, y ∈ U → y ∈ W → ∃ (V : S.Opens) (hV : V ≤ W), y ∈ V ∧ ∃ n : ℕ, ∀ (T : Scheme.{0}) (t : T ⟶ S), Φ T t → (t.app V).hom ((S.presheaf.map (homOfLE hV).op).hom (s ^ n * c)) = 0 := by sorry
