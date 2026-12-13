-- Prove2me | Theorems.hex_6d.hex_9a.Thm_ElliottHalberstam_sum_sum_normSq_eq
-- name    : ElliottHalberstam.sum_sum_normSq_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:34:14.216896+00:00
-- url     : https://prove2.me/theorems/6d9ab9e2-6fe0-5e80-905d-2b4d725f1323
-- title:
--   Expansion of Σ_{k,l < K} |Σ_r b_r e((c + k + l)α_r)|²
-- statement:
--   For reals $\alpha_r$, complex $b_r$ ($r \in s$, finite), real $c$ and $K \in \mathbb{N}$,
--   $$\sum_{k,l < K}\Big|\sum_{r} b_r\, e\big((c+k+l)\alpha_r\big)\Big|^2 = \sum_{r, r'} b_r \overline{b_{r'}}\; e\big(c(\alpha_r - \alpha_{r'})\big)\Big(\sum_{k<K} e\big(k(\alpha_r - \alpha_{r'})\big)\Big)^2,$$
--   where $e(x) = e^{2\pi i x}$.
--
--   _Role:_ the identity that reduces the dual large sieve on a square to Dirichlet kernels.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieve.lean#L300-L327

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam
variable {ι : Type*}

theorem ElliottHalberstam.sum_sum_normSq_eq (α : ι → ℝ) (s : Finset ι) (b : ι → ℂ) (c : ℝ) (K : ℕ) :
    ((∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') *
        (eC (c * (α r - α r')) * (∑ k ∈ range K, eC (k * (α r - α r'))) ^ 2) := by sorry
