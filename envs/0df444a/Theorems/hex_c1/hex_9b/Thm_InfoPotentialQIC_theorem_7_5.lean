-- Prove2me | Theorems.hex_c1.hex_9b.Thm_InfoPotentialQIC_theorem_7_5
-- name    : InfoPotentialQIC.theorem_7_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:06.551584+00:00
-- url     : https://prove2.me/theorems/c19b85dd-4f76-54d3-b6a6-0ecd1d9cacb0
-- title:
--   Theorem 7.5 — $(q_A+1)(q_B+1)=\Omega(n)$ for set disjointness
-- statement:
--   There is a universal constant $c>0$ such that for every integer $n\ge1$, every quantum protocol $\Pi$ computing $\mathrm{DISJ}_n$ with worst-case error at most $1/3$ satisfies
--   $$(q_A(\Pi)+1)(q_B(\Pi)+1)\ge c\,n,$$
--   where $q_A$ and $q_B$ are the total numbers of qubits sent from Alice to Bob and from Bob to Alice. No bound on the number of messages is imposed.
--
--   Differences from the source:
--   - encoding: pure quantum protocol (Definition 2.7): local isometries alternating with transmissions of q_i-qubit registers, prior entangled state, Bob measures at the end → `PureProtocol`: finite register types; inputs loaded as |x⟩_X|y⟩_Y next to an arbitrary unit vector θ on A₀⊗B₀; each message is an isometry U (U†U = I) of the sender's whole register onto (retained register) ⊗ Fin(2^q), the message joining the receiver's register; Bob's final POVM; reason: the same class of protocols: any sender, any order, any finite workspaces, empty messages allowed (q = 0)
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Theorem 7.5, p. 25

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 7.5, p. 25. There is a universal `c > 0` such that for
every integer `n ≥ 1`, every quantum protocol `Π` computing `DISJ_n` with worst-case error at most
`1/3` (any number of messages) satisfies `(q_A(Π) + 1)(q_B(Π) + 1) ≥ c n`, where `q_A`, `q_B` are
the qubits sent from Alice to Bob and from Bob to Alice. -/
theorem theorem_7_5 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n → ∀ P : PureProtocol (Fin n → Bool) (Fin n → Bool) Bool, P.IsValid →
        P.ComputesWithin (DISJ n) (1 / 3) →
          c * n ≤ ((P.qA : ℝ) + 1) * ((P.qB : ℝ) + 1) := by sorry

end InfoPotentialQIC
