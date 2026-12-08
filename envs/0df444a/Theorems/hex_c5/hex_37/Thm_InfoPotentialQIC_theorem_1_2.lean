-- Prove2me | Theorems.hex_c5.hex_37.Thm_InfoPotentialQIC_theorem_1_2
-- name    : InfoPotentialQIC.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:05.522575+00:00
-- url     : https://prove2.me/theorems/c5370a27-d714-5701-8a95-88947c57d9a7
-- title:
--   Theorem 1.2 (corrected: the term $r$ becomes the number of nonempty messages) — $\Omega(\max\{n/r,r\})$ qubits for $r$-message DISJ
-- statement:
--   There is a universal constant $c>0$ such that for all integers $n,r\ge1$, every quantum protocol computing $\mathrm{DISJ}_n$ with at most $r$ messages and worst-case error at most $1/3$ communicates at least $c\max\{n/r,\,m\}$ qubits, where $m\le r$ is the number of its **nonempty** messages (messages of at least one qubit). In particular a protocol whose $r$ messages are all nonempty communicates at least $c\max\{n/r,\,r\}$ qubits, the printed bound.
--
--   Differences from the source:
--   - encoding: pure quantum protocol (Definition 2.7): local isometries alternating with transmissions of q_i-qubit registers, prior entangled state, Bob measures at the end → `PureProtocol`: finite register types; inputs loaded as |x⟩_X|y⟩_Y next to an arbitrary unit vector θ on A₀⊗B₀; each message is an isometry U (U†U = I) of the sender's whole register onto (retained register) ⊗ Fin(2^q), the message joining the receiver's register; Bob's final POVM; reason: the same class of protocols: any sender, any order, any finite workspaces, empty messages allowed (q = 0)
--   - correction: every protocol computing DISJ_n with at most r messages communicates Ω(max{n/r, r}) qubits → every protocol computing DISJ_n with at most r messages communicates at least c·max{n/r, m} qubits, m ≤ r the number of its nonempty messages (q_i ≥ 1); for r nonempty messages this is c·max{n/r, r}; reason: the printed claim is false for r > n: the one-message protocol in which Alice sends x (n qubits) and Bob outputs DISJ_n(x, y) has at most r messages for every r ≥ 1, zero error and QCC = n, while c·max{n/r, r} = c·n² for r = n², which exceeds n once n > 1/c. The counterexample only refutes the r term on protocols with fewer than r nonempty messages; QCC ≥ m always holds, and replacing r by m keeps every protocol of the printed domain and the full n/r term (Theorem 7.2) while giving the printed bound whenever all r messages are nonempty, the reading under which the paper derives Ω(√n) (Section 1.1, proof of Theorem 7.5). See DISPROOF.md
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Theorem 1.2, p. 4

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Theorem 1.2, p. 4, **corrected**: for all integers
`n, r ≥ 1`, every quantum protocol computing `DISJ_n` with at most `r` messages and worst-case error
at most `1/3` communicates at least `Ω(max{n/r, m})` qubits, where `m ≤ r` is the number of its
nonempty messages. (As printed, with `r` in place of `m`, the claim is false for `r > n`: a
one-message protocol sending `x` uses `n` qubits. For a protocol whose `r` messages are all
nonempty, `m = r` and this is the printed bound.) -/
theorem theorem_1_2 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
        ∀ P : PureProtocol (Fin n → Bool) (Fin n → Bool) Bool, P.IsValid →
          P.numMessages ≤ r → P.ComputesWithin (DISJ n) (1 / 3) →
            c * max ((n : ℝ) / r) ((P.steps.sizes.countP (fun q => q ≠ 0) : ℕ) : ℝ) ≤
              (P.QCC : ℝ) := by sorry

end InfoPotentialQIC
