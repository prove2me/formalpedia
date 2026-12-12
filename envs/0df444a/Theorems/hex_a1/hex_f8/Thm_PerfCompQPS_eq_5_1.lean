-- Prove2me | Theorems.hex_a1.hex_f8.Thm_PerfCompQPS_eq_5_1
-- name    : PerfCompQPS.eq_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:04.368284+00:00
-- url     : https://prove2.me/theorems/a1f8294c-2168-5859-8dd1-174e06ea837d
-- title:
--   Equation (5.1): 2^{hd}⟨z|(I + M)^d|z⟩ is an integer in [1, 2^{(h+1)d}]
-- statement:
--   Let $V$ be a verifier over $\mathcal G=\{H,X,\mathrm{Toffoli},S\}$ with $h$ Hadamard gates and acceptance operator $M$ on $w$ proof qubits. For every $d\in\mathbb N$ and every $z\in\{0,1\}^w$, $2^{hd}\langle z|(I+M)^d|z\rangle$ is an integer $N$ with $1\le N\le2^{(h+1)d}$.
--
--   Differences from the source:
--   - generalization: d = w + 3 (Section 5.1) and the verifier V_x of an instance → every d ∈ ℕ and every verifier over 𝒢; reason: the argument (Gaussian-integer entries of 2^h M and I ⪯ (I + M)^d ⪯ 2^d I) does not use the value of d
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Equation (5.1) (Section 5.1, PDF 19), p. 19

import Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Equation (5.1) (p. 19): for a verifier over `𝒢` with `h` Hadamard gates and acceptance operator
`M`, every `d` and every `z ∈ {0,1}^w`, `2^{hd}⟨z|(I + M)^d|z⟩` is an integer `N` with
`1 ≤ N ≤ 2^{(h+1)d}`. -/
theorem eq_5_1 (V : Verifier Gq) (d : ℕ) (z : V.Proof) :
    ∃ N : ℤ, 1 ≤ N ∧ N ≤ 2 ^ ((hadamardCount V.gates + 1) * d) ∧
      (2 : ℂ) ^ (hadamardCount V.gates * d) * ((1 + V.acceptanceOperator) ^ d) z z = N := by sorry

end PerfCompQPS
