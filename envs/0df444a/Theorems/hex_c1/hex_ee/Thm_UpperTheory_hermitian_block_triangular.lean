-- Prove2me | Theorems.hex_c1.hex_ee.Thm_UpperTheory_hermitian_block_triangular
-- name    : UpperTheory.hermitian_block_triangular
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:31:38.814447+00:00
-- url     : https://prove2.me/theorems/c1eef920-a158-458e-804f-0d0f78af572c
-- title:
--   Upper Theory: hermitian block triangular
-- statement:
--   The Upper Theory construction uses the hermitian block triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HermitianBlockTriangular.lean#L3-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HermitianBlockTriangular.lean#L3-L71

import Mathlib
import Definitions.hex_ec.hex_16.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HermitianBlockTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.hermitian_block_triangular :
    ∀ {S : Type} [CommRing S] (τ : S →+* S), (∀ x, τ (τ x) = x) → ∀ {n r : ℕ}
        (J g : Matrix (Fin n) (Fin n) S) (X Y : Matrix (Fin n) (Fin r) S)
        (B : Matrix (Fin r) (Fin r) S) (Xd Yd : Matrix (Fin r) (Fin n) S),
        (J.map τ).transpose = J →
        Xd = (X.map τ).transpose * J → Yd = (Y.map τ).transpose * J →
        Xd * Y = 1 →
        (g.map τ).transpose * J * g = J →
        B.BlockTriangular id → g * X = X * B →
        Yd * X = 1 ∧ Yd * g * X = B ∧ Xd * g = (Xd * g * Y) * Xd ∧
          ∀ i, τ ((Xd * g * Y) i i) * B i i = 1 := by sorry
