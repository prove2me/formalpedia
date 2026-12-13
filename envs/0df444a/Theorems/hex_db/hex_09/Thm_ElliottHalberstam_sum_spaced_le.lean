-- Prove2me | Theorems.hex_db.hex_09.Thm_ElliottHalberstam_sum_spaced_le
-- name    : ElliottHalberstam.sum_spaced_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:33:30.45681+00:00
-- url     : https://prove2.me/theorems/db09beb3-35b2-5281-a224-78214be61677
-- title:
--   For δ-separated points, Σ_{s ≠ r} 1/(4‖α_s − α_r‖²) ≤ 1/δ²
-- statement:
--   Let $(\alpha_r)_{r \in s}$ be finitely many reals that are $\delta$-separated modulo $1$ ($\delta > 0$): $\|\alpha_r - \alpha_{r'}\| \ge \delta$ for $r \ne r'$. Then for each $r \in s$,
--   $$\sum_{r' \in s,\ r' \ne r} \frac{1}{4\,\|\alpha_{r'} - \alpha_r\|^2} \le \frac{1}{\delta^2},$$
--   where $\|\cdot\|$ is the distance to the nearest integer.
--
--   _Role:_ controls the off-diagonal sum in the dual large sieve.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L142-L217

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.sum_spaced_le {ι : Type*} [DecidableEq ι] (α : ι → ℝ) (s : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (r : ι)
    (hr : r ∈ s) :
    ∑ r' ∈ s.erase r, 1 / (4 * distInt (α r' - α r) ^ 2) ≤ 1 / δ ^ 2 := by sorry
