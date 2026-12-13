-- Prove2me | Theorems.hex_65.hex_3e.Thm_ElliottHalberstam_dual_square_le
-- name    : ElliottHalberstam.dual_square_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:34:34.360081+00:00
-- url     : https://prove2.me/theorems/653e6da7-ad0e-5ddb-90b1-900aae6d15ce
-- title:
--   The dual large sieve on the square k, l < K
-- statement:
--   Let $(\alpha_r)_{r \in s}$ be $\delta$-separated modulo $1$ ($\delta > 0$), $b_r \in \mathbb{C}$, $c \in \mathbb{R}$, $K \in \mathbb{N}$. Then
--   $$\sum_{k,l < K}\Big|\sum_{r} b_r\, e\big((c+k+l)\alpha_r\big)\Big|^2 \le \Big(K^2 + \frac{1}{\delta^2}\Big)\sum_r |b_r|^2,$$
--   where $e(x) = e^{2\pi i x}$.
--
--   _Role:_ the core estimate from which the dual large sieve follows.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L331-L382

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam
variable {ι : Type*}
variable [DecidableEq ι]

theorem ElliottHalberstam.dual_square_le (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (b : ι → ℂ) (c : ℝ)
    (K : ℕ) :
    ∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2 ≤
      ((K : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by sorry
