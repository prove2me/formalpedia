-- Prove2me | Theorems.hex_a4.hex_29.Thm_ElliottHalberstam_dual_largeSieve
-- name    : ElliottHalberstam.dual_largeSieve
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:34:46.840239+00:00
-- url     : https://prove2.me/theorems/a4299857-9b90-5686-960e-7517c4638e3c
-- title:
--   The dual large sieve inequality
-- statement:
--   Let $(\alpha_r)_{r \in s}$ be finitely many reals that are $\delta$-separated modulo $1$ ($\delta > 0$), $b_r \in \mathbb{C}$, $c \in \mathbb{R}$ and $N \in \mathbb{N}$. Then
--   $$\sum_{n=0}^{N-1}\Big|\sum_{r} b_r\, e\big((c+n)\alpha_r\big)\Big|^2 \le \Big(4N + \frac{5}{\delta} + 4\Big)\sum_r |b_r|^2,$$
--   where $e(x) = e^{2\pi i x}$.
--
--   _Role:_ by duality, gives the additive large sieve inequality.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L384-L445

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam
variable {ι : Type*}
variable [DecidableEq ι]

theorem ElliottHalberstam.dual_largeSieve (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (b : ι → ℂ) (c : ℝ)
    (N : ℕ) :
    ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2 ≤
      (4 * N + 5 / δ + 4) * ∑ r ∈ s, ‖b r‖ ^ 2 := by sorry
