-- Prove2me | Theorems.hex_c1.hex_26.Thm_StabExtentRank_theorem_1_2
-- name    : StabExtentRank.theorem_1_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:04.46749+00:00
-- url     : https://prove2.me/theorems/c1262a69-71c4-574f-b7ea-5892e67761c6
-- title:
--   Theorem 1.2 — Clifford rank–coefficient norm bound
-- statement:
--   There is a universal constant $c>0$ such that, for every $n\ge1$, every $k\ge1$ and every operator $A$ on $n$ qubits (not necessarily unitary) with Clifford rank $\chi_C(A)\le k$,
--   $$\Lambda_C(A)^2\le2^{c\sqrt{k\log_2(k+1)}}\,2^{-n}\|A\|_F^2.\tag{1.2}$$
--
--   The factor $2^{-n}\|A\|_F^2$ is the squared norm of the normalized Choi vector of $A$ and equals one for unitaries. The bound applies to non-unitary operators, which gives the Boolean-function and stable-rank consequences.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Theorem 1.2, p. 3

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Theorem 1.2 (Clifford rank–coefficient norm bound; arXiv:2610.06819v1, p. 3). There is a
universal constant `c > 0` such that for every `n ≥ 1`, every `k ≥ 1` and every operator `A` on
`n` qubits (not necessarily unitary) with `χ_C(A) ≤ k`,
`Λ_C(A)² ≤ 2^{c √(k log₂(k+1))} 2^{-n} ‖A‖_F²` (eq. (1.2)). -/
theorem theorem_1_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ A : Op n, cliffRank A ≤ k →
      lamC A ^ 2 ≤ (2 : ℝ) ^ (c * Real.sqrt ((k : ℝ) * Real.logb 2 ((k : ℝ) + 1))) *
        ((2 : ℝ) ^ n)⁻¹ * frobSq A := by sorry

end StabExtentRank
