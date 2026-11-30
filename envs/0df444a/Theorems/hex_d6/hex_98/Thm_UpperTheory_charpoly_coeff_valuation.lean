-- Prove2me | Theorems.hex_d6.hex_98.Thm_UpperTheory_charpoly_coeff_valuation
-- name    : UpperTheory.charpoly_coeff_valuation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:53.773177+00:00
-- url     : https://prove2.me/theorems/d6981c6f-63fa-4f54-b5f1-42e3f1e2f3fb
-- title:
--   Upper Theory: charpoly coeff valuation
-- statement:
--   The Upper Theory construction uses the charpoly coeff valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharpolyCoeffValuation.lean#L81-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharpolyCoeffValuation.lean#L81-L129

import Mathlib
import Definitions.hex_7a.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharpolyCoeffValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.charpoly_coeff_valuation :
    ∀ {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (n : ℕ)
        (M : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
        (∀ i j, v (M i j) ≤ 1) → (∀ i j, j < i → v (M i j) < 1) → v M.det = 1 →
        StrictMono (fun i => v (d i)) → (∀ i, d i ≠ 0) →
        ∀ k ≤ n, v ((Matrix.diagonal d * M).charpoly.coeff k) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), v (d i) := by sorry
