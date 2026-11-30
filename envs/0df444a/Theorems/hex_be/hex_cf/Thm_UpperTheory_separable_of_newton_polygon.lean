-- Prove2me | Theorems.hex_be.hex_cf.Thm_UpperTheory_separable_of_newton_polygon
-- name    : UpperTheory.separable_of_newton_polygon
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:11.437937+00:00
-- url     : https://prove2.me/theorems/becf72c8-a9b9-414f-873d-44a03d9b6b1e
-- title:
--   Upper Theory: separable of newton polygon
-- statement:
--   The Upper Theory construction uses the separable of newton polygon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SeparableOfNewtonPolygon.lean#L116-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SeparableOfNewtonPolygon.lean#L116-L177

import Mathlib
import Definitions.hex_f8.hex_95.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SeparableOfNewtonPolygon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.separable_of_newton_polygon :
    ∀ {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (n : ℕ) (γ : Fin n → Γ),
        StrictMono γ → (∀ i, γ i ≠ 0) → ∀ p : Polynomial K, p.Monic → p.natDegree = n →
        (∀ k ≤ n, v (p.coeff k) = ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), γ i) → p.Separable := by sorry
