-- Prove2me | Theorems.hex_73.hex_d1.Thm_StabExtentRank_theorem_5_2
-- name    : StabExtentRank.theorem_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:05.334758+00:00
-- url     : https://prove2.me/theorems/73d19413-be67-57a3-8e57-fd1369cc12cf
-- title:
--   Theorem 5.2 — Clifford stable-rank uncertainty
-- statement:
--   If $A\ne0$ is an operator on $n$ qubits of Clifford rank at most $k$, then
--   $$\operatorname{sr}(A)=\frac{\|A\|_F^2}{\|A\|_{\mathrm{op}}^2}\ge\frac{2^n}{B(k)},\tag{5.1}$$
--   and in particular $\operatorname{rank}A\ge2^n/B(k)$.
--
--   Operators with low Clifford rank are therefore far from low rank.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Theorem 5.2, p. 18

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Theorem 5.2 (Clifford stable-rank uncertainty; arXiv:2610.06819v1, p. 18). If `A ≠ 0` is an
`n`-qubit operator of Clifford rank at most `k`, then `sr(A) ≥ 2^n / B(k)` (eq. (5.1)); in
particular `rank A ≥ 2^n / B(k)`. -/
theorem theorem_5_2 {n : ℕ} (A : Op n) (hA : A ≠ 0) (k : ℕ) (hk : cliffRank A ≤ k) :
    (2 : ℝ) ^ n / boundB k ≤ stableRank A ∧ (2 : ℝ) ^ n / boundB k ≤ (A.rank : ℝ) := by sorry

end StabExtentRank
