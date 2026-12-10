-- Prove2me | Theorems.hex_b9.hex_14.Thm_GlobalTheory_T_perfect_pairing_dual_symplectic
-- name    : GlobalTheory.T.perfect_pairing_dual_symplectic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T20:49:12.648578+00:00
-- url     : https://prove2.me/theorems/b914e3aa-0544-54e6-8173-7b80b83b420b
-- title:
--   T: perfect pairing dual symplectic
-- statement:
--   The T construction uses the perfect pairing dual symplectic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectPairingDualSymplecticStatement.lean#L5-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectPairingDualSymplecticStatement.lean#L5-L16

import Mathlib
import Definitions.hex_fe.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectPairingDualSymplectic
import Mathlib
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectPairingDualSymplecticStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.perfect_pairing_dual_symplectic : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (N : Type 1) [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (g : ℕ),
    Module.Finite R N → Module.Projective R N → (∀ P : PrimeSpectrum R, Module.rankAtStalk N P = 2 * g) →
    ∀ b : M →ₗ[R] M →ₗ[R] R, b.IsPerfPair →
    ∀ φ : Module.Dual R N →ₗ[R] Module.Dual R N →ₗ[R] R,
      (∀ (x y : Module.Dual R N) (u v : M), (∀ w, x (e w) = b w u) → (∀ w, y (e w) = b w v) →
        φ x y = b u v) →
    ∀ S : Submodule R N, (∃ S' : Submodule R N, IsCompl S S') →
      (∀ P : PrimeSpectrum R, Module.rankAtStalk S P = g) →
      (∀ x y : Module.Dual R N, (∀ c ∈ S, x c = 0) → (∀ c ∈ S, y c = 0) → φ x y = 0) →
      ∀ u v : M, e u ∈ S → e v ∈ S → b u v = 0 := by sorry
