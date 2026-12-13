-- Prove2me | Theorems.hex_53.hex_0d.Thm_ElliottHalberstam_E_le_ETheta
-- name    : ElliottHalberstam.E_le_ETheta
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:50:19.984812+00:00
-- url     : https://prove2.me/theorems/530d9549-cf47-5eb0-a908-3bbb40683805
-- title:
--   E(N; q) bounded by a weighted sum of E_ϑ(n; q)
-- statement:
--   For $N \ge 2$ and $q \ge 1$,
--   $$E(N;q) \le \frac{E_\vartheta(N;q)}{\log N} + \sum_{n=2}^{N-1}\Big(\frac1{\log n} - \frac1{\log(n+1)}\Big)E_\vartheta(n;q),$$
--   where $E(N;q) = \max_{(a,q)=1}|\pi(N;q,a) - \pi(N)/\varphi(q)|$ and $E_\vartheta$ is the same with $\vartheta$.
--
--   _Role:_ the pointwise partial-summation step from $\vartheta$ to $\pi$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PartialSummation.lean#L133-L147

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.E_le_ETheta {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    E N q ≤ 1 / Real.log N * ETheta N q +
      ∑ n ∈ Ico 2 N, (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) * ETheta n q := by sorry
