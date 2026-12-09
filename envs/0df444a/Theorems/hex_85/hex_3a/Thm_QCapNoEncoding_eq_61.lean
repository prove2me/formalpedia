-- Prove2me | Theorems.hex_85.hex_3a.Thm_QCapNoEncoding_eq_61
-- name    : QCapNoEncoding.eq_61
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:57.478738+00:00
-- url     : https://prove2.me/theorems/853ad7dc-f4df-5b39-974e-071d3e91a964
-- title:
--   Main result (Eq. (61)) — the erasure channel has $Q_E=Q_P=\max\{1-2p,0\}$
-- statement:
--   For every erasure probability $p\in[0,1]$, the quantum erasure channel $\chi_p$ (a qubit is erased to the flag $|3\rangle$ with probability $p$) satisfies
--   $$Q_E(\chi_p)=Q_P(\chi_p)=\max\{1-2p,0\}\qquad(61),$$
--   with $Q_E$ as in Definition 1 and $Q_P$ the protected-subspace capacity (declared reading, see `QCapNoEncoding.Capacity`). Both defining sets are nonempty and bounded above.
--
--   Differences from the source:
--   - reading: Q_P, the protected-subspace capacity of Ref. [6] (not defined in the paper) → QP: sup of q with, for every ε > 0, N ≥ 1, a nonzero subspace V of H_in^{⊗N} with log2(dim V)/N = q and a CPTP decoding D with ⟨ψ|(D∘χ^{⊗N})(|ψ⟩⟨ψ|)|ψ⟩ > 1 − ε for every unit ψ ∈ V; reason: the paper uses the definition of Ref. [6] without restating it; this reading follows Definition 1 with a protected subspace and worst-case pure-state fidelity
--   - reading: p (no domain written in (61)) → p ∈ [0, 1]; reason: p is the erasure probability; the paper covers p ≥ 1/2 by Q_P = 0 from Ref. [6] (p. 13) and p < 1/2 by (59)–(60)
--   - encoding: χ_p(ρ) = (1 − p)ρ + p|3⟩⟨3| on qubit states → the linear extension (1 − p) ιXι† + p tr(X)|3⟩⟨3|; reason: the same map on density operators
--   - encoding: sup in the definitions of Q_E and Q_P → sSup, with the conclusion that both sets are nonempty and bounded above; reason: no default value of sSup carries the equality (in particular at p ≥ 1/2, where the value is 0)
--   - reading: ρ 'on a block of N copies of the input Hilbert space', E and D acting 'on such block density operators' (p. 3), in Definition 1 → ρ on H_in^{⊗N}, E : L(H_in^{⊗N}) → L(H_in^{⊗N}), D : L(H_out^{⊗N}) → L(H_in^{⊗N}), N ≥ 1 (QESet); reason: the composition D∘χ^{⊗N}∘E must map the space of ρ to itself for F_e to be defined
--   - reading: log in S and I_c (base not written in (2), (3), (47)) → entropies in bits (BNSNoisyChannel.entropy, log base 2); reason: the paper works in bits throughout: H2 is written with log2 (p. 3) and the erasure capacity 1 - 2p is in qubits; in nats the value would be (1 − 2p) ln 2
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Main result (Eq. (61)), p. 5

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Main result, Eq. (61) (pp. 5, 15): for every `p ∈ [0, 1]`, the erasure channel
`χ_p : L(ℂ²) → L(ℂ³)` has `Q_E(χ_p) = Q_P(χ_p) = max{1 − 2p, 0}`; the sets defining `Q_E(χ_p)`
(Definition 1) and `Q_P(χ_p)` (protected-subspace capacity, declared reading) are nonempty and
bounded above. -/
theorem eq_61 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (QESet (erasureChannel p)).Nonempty ∧ BddAbove (QESet (erasureChannel p)) ∧
      QE (erasureChannel p) = max (1 - 2 * p) 0 ∧
      (QPSet (erasureChannel p)).Nonempty ∧ BddAbove (QPSet (erasureChannel p)) ∧
      QP (erasureChannel p) = max (1 - 2 * p) 0 := by sorry

end QCapNoEncoding
