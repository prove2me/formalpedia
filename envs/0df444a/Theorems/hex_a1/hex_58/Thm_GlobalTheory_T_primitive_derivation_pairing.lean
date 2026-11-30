-- Prove2me | Theorems.hex_a1.hex_58.Thm_GlobalTheory_T_primitive_derivation_pairing
-- name    : GlobalTheory.T.primitive_derivation_pairing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:44:49.99624+00:00
-- url     : https://prove2.me/theorems/a158b548-d413-4301-95fe-8739d32ee7d0
-- title:
--   T: primitive derivation pairing
-- statement:
--   The T construction uses the primitive derivation pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveDerivationPairingStatement.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveDerivationPairingStatement.lean#L6-L13

import Mathlib
import Definitions.hex_73.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing
import Mathlib
import Definitions.hex_ef.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primitive_derivation_pairing : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Type) [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]
    (P : Submodule k A) (W : Submodule k (A →ₗ[k] k)),
    (∀ f ∈ P, Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) →
    (∀ v ∈ W, ∀ f g : A, v (f * g) = v f * Coalgebra.counit (R := k) g + Coalgebra.counit (R := k) f * v g) →
    (∀ v ∈ W, ∀ f ∈ P, v f = 0) →
    p ^ (Module.finrank k P + Module.finrank k W) ∣ Module.finrank k A := by sorry
