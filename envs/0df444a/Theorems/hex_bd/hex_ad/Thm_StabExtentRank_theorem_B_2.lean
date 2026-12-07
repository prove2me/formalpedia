-- Prove2me | Theorems.hex_bd.hex_ad.Thm_StabExtentRank_theorem_B_2
-- name    : StabExtentRank.theorem_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:25.416394+00:00
-- url     : https://prove2.me/theorems/bdad8287-72ae-577c-991d-483c832aeb5b
-- title:
--   Theorem B.2 — operator bounds imply state bounds
-- statement:
--   Let $B:\mathbb N\to\mathbb R$ be nondecreasing and suppose $\Lambda_C(A)^2\le B(j)\,2^{-n}\|A\|_F^2$ for every operator $A$ on $n$ qubits with $\chi_C(A)\le j$, for every $j$. Then every vector $|v\rangle$ on $n$ qubits of stabilizer rank at most $k\ge1$ satisfies
--   $$\xi(|v\rangle)\le B(2k-1)\,\||v\rangle\|^2.\tag{B.2}$$
--   In particular, with the function $B$ of Definition 4.8 (Corollary 4.9), $\xi(|v\rangle)\le B(2k-1)\||v\rangle\|^2$ for every $n$, every $k\ge1$ and every $|v\rangle$ with $\chi(|v\rangle)\le k$.
--
--   Any operator rank–norm inequality thus yields a state rank–extent inequality with linear overhead in the rank.
--
--   Differences from the source:
--   - generalization: B bounds operators on every number of qubits → the hypothesis is needed only for operators on the same n qubits as v; reason: weaker hypothesis; the paper's hypothesis implies it
--   - generalization: every pure state |v⟩ → every vector v; reason: both sides of (B.2) scale by |λ|², so the bound for unit vectors (and v = 0) gives it for every vector; at unit v it is the paper's statement
--   - encoding: stabilizer rank at most k, k ≥ 1 → 1 ≤ k, natural-number 2k − 1; reason: k = 0 forces v = 0 and 2k − 1 would underflow
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Theorem B.2, p. 30

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Theorem B.2 (Operator bounds imply state bounds; arXiv:2610.06819v1, p. 30). Suppose a
nondecreasing `B : ℕ → ℝ` satisfies `Λ_C(A)² ≤ B(j) 2^{-n} ‖A‖_F²` for every `n`-qubit operator
`A` with `χ_C(A) ≤ j` (every `j`). Then every vector `v` on `n` qubits of stabilizer rank at most
`k ≥ 1` satisfies `ξ(v) ≤ B(2k - 1) ‖v‖²` (eq. (B.2)). In particular, with the function `B` of
Definition 4.8 (Corollary 4.9), `ξ(v) ≤ B(2k - 1) ‖v‖²`. -/
theorem theorem_B_2 :
    (∀ (n : ℕ) (B : ℕ → ℝ), Monotone B →
      (∀ (j : ℕ) (A : Op n), cliffRank A ≤ j → lamC A ^ 2 ≤ B j * ((2 : ℝ) ^ n)⁻¹ * frobSq A) →
      ∀ k : ℕ, 1 ≤ k → ∀ v : QState n, stabRank v ≤ k → extent v ≤ B (2 * k - 1) * normSq v) ∧
    (∀ (n k : ℕ), 1 ≤ k → ∀ v : QState n, stabRank v ≤ k →
      extent v ≤ boundB (2 * k - 1) * normSq v) := by sorry

end StabExtentRank
