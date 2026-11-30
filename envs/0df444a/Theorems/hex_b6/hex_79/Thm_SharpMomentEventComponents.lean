-- Prove2me | Theorems.hex_b6.hex_79.Thm_SharpMomentEventComponents
-- name    : SharpMomentEventComponents
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:41:32.604594+00:00
-- url     : https://prove2.me/theorems/b679aaab-32df-5520-9d67-ef2fa9d91624
-- title:
--   Sharp component bound for finite moment event probabilities
-- statement:
--   Fix the first r moments of probability laws on finitely many distinct real nodes. If the feasible law is nonunique, the set of probabilities achieved by deterministic events has at most 2^r interval components. For r at least one and any r+2 distinct nodes, there are prescribed moments for which exactly 2^r components occur, all of positive length.
-- source:
--   Formalized research result, inventory entry S03-07.

import Definitions.hex_36.hex_36.Def_B66S0307
open scoped BigOperators
open Polynomial
open MomentClusters

theorem SharpMomentEventComponents : (∀ {n r : ℕ} (x : Fin n→ℝ) (p : Law n), Function.Injective x → (∃ q : Law n, SameMoments r x p q ∧ p.mass≠q.mass) → componentAtMost (eventProbabilitySet r x p) (2^r)) ∧ (∀ {r : ℕ} (x : Fin (r+2)→ℝ), 0<r → Function.Injective x → ∃ p : Law (r+2), (∃ q : Law (r+2), SameMoments r x p q ∧ p.mass≠q.mass) ∧ componentAtMost (eventProbabilitySet r x p) (2^r) ∧ separatedComponents (eventProbabilitySet r x p) (2^r)) := by sorry
