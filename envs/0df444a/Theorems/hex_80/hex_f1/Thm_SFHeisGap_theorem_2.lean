-- Prove2me | Theorems.hex_80.hex_f1.Thm_SFHeisGap_theorem_2
-- name    : SFHeisGap.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:40.829753+00:00
-- url     : https://prove2.me/theorems/80f154f4-90fa-5786-8119-8e723145962e
-- title:
--   Theorem 2 (Relative spectral gap) — for PSD $K\in LY(r)$, $r>1$: $\lambda_1>0$ is non-degenerate and $\lambda_2/\lambda_1\le r^{-2}$
-- statement:
--   Suppose $r>1$ and $K\in LY(r)$ is a positive semidefinite $n$-qubit operator, with eigenvalues $\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_{2^n}$ counted with multiplicity. Then the largest eigenvalue $\lambda_1$ is positive and non-degenerate (its eigenspace is one-dimensional). Furthermore, when $n\ge1$, $\lambda_2/\lambda_1\le1/r^2$ (7).
--
--   Differences from the source:
--   - encoding: λ_1 ≥ λ_2 ≥ ⋯ ≥ λ_{2^n}, the eigenvalues of K → eigLam K k: the characteristic roots of K (with multiplicity, real parts) sorted decreasingly; reason: K is positive semidefinite, hence Hermitian with real characteristic roots counted with multiplicity; same values
--   - encoding: non-degenerate eigenvalue → the eigenspace {v : A v = λ v} has finrank 1 over ℂ; reason: the definition of non-degenerate
--   - encoding: λ_2/λ_1 ≤ 1/r² for every n → the ratio clause under 1 ≤ n; reason: λ_2 exists only when 2^n ≥ 2; at n = 0 the first two clauses are still stated
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Theorem 2, p. 4

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Theorem 2 (Relative spectral gap)** (arXiv:2607.14401v1, Theorem 2, p. 4). Suppose `r > 1`
and `K ∈ LY(r)` is a positive semidefinite `n`-qubit operator, with eigenvalues
`λ_1 ≥ λ_2 ≥ ⋯ ≥ λ_{2^n}` counted with multiplicity. Then the largest eigenvalue `λ_1` is positive
and non-degenerate (its eigenspace is one-dimensional). Furthermore, if `n ≥ 1` (so that `λ_2`
exists), `λ_2/λ_1 ≤ 1/r²` (7). -/
theorem theorem_2 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) :
    0 < eigLam K 1 ∧ Module.finrank ℂ (eigSpace K (eigLam K 1)) = 1 ∧
      (1 ≤ n → eigLam K 2 / eigLam K 1 ≤ 1 / r ^ 2) := by sorry

end SFHeisGap
