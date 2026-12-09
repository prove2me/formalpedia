-- Prove2me | Theorems.hex_59.hex_1a.Thm_Noba2021_Bridges_finiteVerificationClosedUnderApproximation
-- name    : Noba2021.Bridges.finiteVerificationClosedUnderApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:02:09.211808+00:00
-- url     : https://prove2.me/theorems/591a5895-55d4-5076-a64f-a79766bd98c1
-- title:
--   Finite verification is closed under pointwise payoff approximation
-- statement:
--   When both discounted cash terms are finite, pass the real inequality to pointwise payoff limits and transport it back to the exact extended-real form.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_60.hex_55.Thm_Noba2021_Bridges_finiteCashRealToEReal
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finiteVerificationClosedUnderApproximation (L R : ℝ≥0∞) (β c z w : ℝ)
    (hL : L<⊤) (hR : R<⊤) (u v : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 w))
    (h : ∀ n, L.toReal-β*R.toReal+c*u n≤v n) :
    (L:EReal)-(β:EReal)*(R:EReal)+((c*z:ℝ):EReal)≤(w:EReal) := by sorry
