-- Prove2me | Theorems.hex_bc.hex_02.Thm_LeeHildebrand2026_features_iff
-- name    : LeeHildebrand2026.features_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:25:50.385791+00:00
-- url     : https://prove2.me/theorems/bc02846b-b535-590c-86fb-4174d8ed81a4
-- title:
--   Pricing in terms of features of the competitor's decision
-- statement:
--   If the payoff has the form f(x) + g(x)^T phi(x') for a feature map phi of the opponent's strategy x', then PR(S) is feasible if and only if some unsampled x and some point v of the convex hull of the features satisfy f(x) + g(x)^T v >= f(s) + g(s)^T v for every sampled s.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 4.1, Proposition prop:features

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem features_iff {a b K : ℕ} (M : Fin a → Fin b → ℝ) (S : Finset (Fin a))
    (φ : Fin b → (Fin K → ℝ)) (f : Fin a → ℝ) (g : Fin a → Fin K → ℝ)
    (hM : ∀ x j, M x j = f x + ∑ k, g x k * φ j k) :
    PricingFeasible M S ↔ ∃ x, x ∉ S ∧ ∃ v ∈ convexHull ℝ (Set.range φ),
      ∀ s ∈ S, f s + ∑ k, g s k * v k ≤ f x + ∑ k, g x k * v k := by sorry

end LeeHildebrand2026
