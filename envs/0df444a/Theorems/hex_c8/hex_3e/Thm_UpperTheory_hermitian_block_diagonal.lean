-- Prove2me | Theorems.hex_c8.hex_3e.Thm_UpperTheory_hermitian_block_diagonal
-- name    : UpperTheory.hermitian_block_diagonal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:31:39.676684+00:00
-- url     : https://prove2.me/theorems/c83ecc7a-7e1b-44b7-953c-93be02baff07
-- title:
--   Upper Theory: hermitian block diagonal
-- statement:
--   The Upper Theory construction uses the hermitian block diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HermitianBlockDiagonal.lean#L33-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HermitianBlockDiagonal.lean#L33-L173

import Mathlib
import Definitions.hex_9c.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HermitianBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.hermitian_block_diagonal :
    ∀ {S : Type} [CommRing S] (τ : S →+* S), (∀ x, τ (τ x) = x) → ∀ {n r : ℕ}
        (J g P m : Matrix (Fin n) (Fin n) S) (X Y : Matrix (Fin n) (Fin r) S)
        (C : Matrix (Fin r) (Fin r) S) (Xd Yd : Matrix (Fin r) (Fin n) S) (d e : Fin r → S),
        (J.map τ).transpose = J → IsUnit J.det →
        Xd = (X.map τ).transpose * J → Yd = (Y.map τ).transpose * J →
        Xd * X = 0 → Yd * Y = 0 → Xd * Y = 1 →
        (g.map τ).transpose * J * g = J →
        Xd * g = C * Xd →
        (∀ i, τ (e i) * d i = 1) →
        P = 1 - X * Yd - Y * Xd →
        m = (X * Matrix.diagonal d) * Yd + (Y * Matrix.diagonal e) * Xd + P * g * P →
        IsUnit m.det ∧ (m.map τ).transpose * J * m = J ∧
          m * X = X * Matrix.diagonal d ∧ m * Y = Y * Matrix.diagonal e := by sorry
