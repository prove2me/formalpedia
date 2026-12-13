-- Prove2me | Theorems.hex_bc.hex_7b.Thm_ElliottHalberstam_farey_spaced
-- name    : ElliottHalberstam.farey_spaced
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:34:57.97058+00:00
-- url     : https://prove2.me/theorems/bc7b6ee0-45b7-57a0-8a24-037b73cbefc7
-- title:
--   Distinct Farey fractions with denominators ≤ Q are 1/Q²-separated mod 1
-- statement:
--   For $Q \in \mathbb{N}$, any two distinct fractions $b/q$ with $1 \le q \le Q$, $0 \le b < q$, $\gcd(b, q) = 1$ (indexed by `fareyIndex Q`, as points `fareyPoint`) satisfy
--   $$\Big\| \frac{b}{q} - \frac{b'}{q'} \Big\| \ge \frac{1}{Q^2},$$
--   where $\|\cdot\|$ is the distance to the nearest integer.
--
--   _Role:_ the separation that makes the large sieve applicable at the Farey fractions.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L40-L84

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.farey_spaced {Q : ℕ} : ∀ p ∈ fareyIndex Q, ∀ p' ∈ fareyIndex Q, p ≠ p' →
    1 / (Q : ℝ) ^ 2 ≤ distInt (fareyPoint p - fareyPoint p') := by sorry
