-- Prove2me | Theorems.hex_72.hex_ce.Thm_ElliottHalberstam_ETheta_le_E
-- name    : ElliottHalberstam.ETheta_le_E
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:50:31.352177+00:00
-- url     : https://prove2.me/theorems/72ce4b52-06e5-5759-8ad3-f72c871b6b7d
-- title:
--   E_ϑ(N; q) bounded by a weighted sum of E(n; q)
-- statement:
--   For $N \ge 2$ and $q \ge 1$,
--   $$E_\vartheta(N;q) \le E(N;q)\log N + \sum_{n=2}^{N-1}\big(\log(n+1) - \log n\big)E(n;q),$$
--   where $E$ and $E_\vartheta$ are the error terms for $\pi$ and $\vartheta$ in progressions modulo $q$.
--
--   _Role:_ the pointwise partial-summation step from $\pi$ to $\vartheta$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PartialSummation.lean#L149-L163

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.ETheta_le_E {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    ETheta N q ≤ Real.log N * E N q +
      ∑ n ∈ Ico 2 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) * E n q := by sorry
