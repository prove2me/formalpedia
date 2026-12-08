-- Prove2me | Theorems.hex_72.hex_7c.Thm_InfoPotentialQIC_theorem_8_1
-- name    : InfoPotentialQIC.theorem_8_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:25.175786+00:00
-- url     : https://prove2.me/theorems/727ce2b2-b1ac-5753-a15a-5e9e56c5ff0f
-- title:
--   Theorem 8.1 — an asymmetric protocol for set disjointness
-- statement:
--   There are universal constants such that: (a) for all integers $n$ and $1\le m\le\sqrt n$ there is a quantum protocol computing $\mathrm{DISJ}_n$ with worst-case error at most $1/3$, Bob producing the final output, with
--   $$q_A=O(m\log(n+2)),\qquad q_B=O\Big(\frac nm\log(m+1)+m\log^2(m+1)\Big);$$
--   (b) in particular, for $C\log(n+2)\le a\le c\sqrt n$ there is such a protocol with $q_A\le a$ and
--   $$q_B=O\Big(\frac{n\log(n+2)}a\log\Big(2+\frac a{\log(n+2)}\Big)\Big).$$
--
--   Differences from the source:
--   - encoding: pure quantum protocol (Definition 2.7): local isometries alternating with transmissions of q_i-qubit registers, prior entangled state, Bob measures at the end → `PureProtocol`: finite register types; inputs loaded as |x⟩_X|y⟩_Y next to an arbitrary unit vector θ on A₀⊗B₀; each message is an isometry U (U†U = I) of the sender's whole register onto (retained register) ⊗ Fin(2^q), the message joining the receiver's register; Bob's final POVM; reason: the same class of protocols: any sender, any order, any finite workspaces, empty messages allowed (q = 0)
--   - reading: log in O(·) bounds → natural logarithm; reason: a change of base changes only the constants in O(·)
--   - reading: the constants C, c in 'C log(n + 2) ≤ a ≤ c√n' and the O(·) constants → existentially quantified positive constants, chosen before n, m and a; reason: the O(·) and range constants are absolute in the paper's argument (the proof picks C₀, η and the sampling levels independently of n)
--   - reading: 'a quantum protocol' using shared randomness, projections and early stopping (proof sketch) → a valid pure protocol of Definition 2.7 (shared randomness from the prior entangled state, intermediate projections and early stopping implemented coherently); reason: the upper bound must live in the same model as the lower bounds (Theorems 7.2, 7.5)
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Theorem 8.1, p. 26

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 8.1, p. 26. For every integer `1 ≤ m ≤ √n` there is a
quantum protocol computing `DISJ_n` with worst-case error at most `1/3`, Bob producing the final
output, with `q_A = O(m log(n + 2))` and `q_B = O((n/m) log(m + 1) + m log²(m + 1))`. In particular,
for `C log(n + 2) ≤ a ≤ c √n` there is such a protocol with `q_A ≤ a` and
`q_B = O((n log(n + 2)/a) log(2 + a/log(n + 2)))`. Natural logarithms; all constants universal. -/
theorem theorem_8_1 :
    (∃ K : ℝ, 0 < K ∧
      ∀ n m : ℕ, 1 ≤ m → (m : ℝ) ≤ Real.sqrt n →
        ∃ P : PureProtocol (Fin n → Bool) (Fin n → Bool) Bool, P.IsValid ∧
          P.ComputesWithin (DISJ n) (1 / 3) ∧
          (P.qA : ℝ) ≤ K * m * Real.log (n + 2) ∧
          (P.qB : ℝ) ≤ K * ((n / m) * Real.log (m + 1) + m * Real.log (m + 1) ^ 2)) ∧
    (∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (n : ℕ) (a : ℝ), C * Real.log (n + 2) ≤ a → a ≤ c * Real.sqrt n →
        ∃ P : PureProtocol (Fin n → Bool) (Fin n → Bool) Bool, P.IsValid ∧
          P.ComputesWithin (DISJ n) (1 / 3) ∧
          (P.qA : ℝ) ≤ a ∧
          (P.qB : ℝ) ≤ K * (n * Real.log (n + 2) / a) * Real.log (2 + a / Real.log (n + 2))) := by sorry

end InfoPotentialQIC
