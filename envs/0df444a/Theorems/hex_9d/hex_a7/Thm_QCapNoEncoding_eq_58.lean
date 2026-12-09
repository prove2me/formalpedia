-- Prove2me | Theorems.hex_9d.hex_a7.Thm_QCapNoEncoding_eq_58
-- name    : QCapNoEncoding.eq_58
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:39.838029+00:00
-- url     : https://prove2.me/theorems/9da71006-3a5c-5cdf-a3af-696e8058d7cb
-- title:
--   Eq. (58) — $\lim_N\frac1N\max_\rho I_c(\rho,\chi_p^{\otimes N})\le1-2p$ for $p<1/2$, attained by $\rho=I/2^N$
-- statement:
--   Let $0\le p<\frac12$ and let $\chi_p$ be the qubit erasure channel. The limit
--   $$L=\lim_{N\to\infty}\frac1N\max_\rho I_c(\rho,\chi_p^{\otimes N})$$
--   exists, the maximum ranging over all density operators $\rho$ on $(\mathbb C^2)^{\otimes N}$, and $L\le1-2p$ (58). Moreover the bound is achieved by the maximally mixed input: $I_c(I/2^N,\chi_p^{\otimes N})=N(1-2p)$ for every $N\ge1$.
--
--   Differences from the source:
--   - encoding: max over ρ → capUnitaryN (published BNSNoisyChannel.Capacity): sSup of the attained values of I_c(ρ, χ^{⊗N}) over density operators ρ; reason: the set is nonempty and bounded above by N log2 3, and the maximum is attained (continuity on a compact set), so sSup is the same number
--   - encoding: lim_{N→∞} (…) ≤ 1 − 2p → there is L with (1/N) capUnitaryN → L and L ≤ 1 − 2p; reason: the statement concludes that the limit exists; no default value of a divergent limit enters it
--   - reading: '(note that this bound is achieved by taking ρ = I/2^N)' → I_c(I/2^N, χ_p^{⊗N}) = N(1 − 2p) for every N ≥ 1; reason: the computation (48) at ρ = I/2^N gives exactly N(1 − 2p) for each N; this implies that L = 1 − 2p
--   - encoding: χ_p(ρ) = (1 − p)ρ + p|3⟩⟨3| on qubit states → the linear extension (1 − p) ιXι† + p tr(X)|3⟩⟨3| on all operators; reason: the same map on density operators; the tensor power is defined through the operator basis and needs a linear map
--   - reading: p < 1/2 (lower end not written at (58)) → 0 ≤ p < 1/2; reason: p is an erasure probability (p. 13); negative p is not a channel
--   - reading: log in S and I_c (base not written in (2), (3), (47)) → entropies in bits (BNSNoisyChannel.entropy, log base 2); reason: the paper works in bits throughout: H2 is written with log2 (p. 3) and the erasure capacity 1 - 2p is in qubits; in nats the value would be (1 − 2p) ln 2
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Eq. (58), p. 15

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Eq. (58) (p. 15): for the erasure channel `χ_p` with `0 ≤ p < 1/2`, the sequence
`(1/N) max_ρ I_c(ρ, χ_p^{⊗N})` (maximum over all density operators `ρ` on `(ℂ²)^{⊗N}`, written as
the supremum `capUnitaryN`) converges to a limit `L ≤ 1 − 2p`; and the bound is achieved by the
maximally mixed input: `I_c(I/2^N, χ_p^{⊗N}) = N (1 − 2p)` for every `N ≥ 1`. -/
theorem eq_58 (p : ℝ) (hp0 : 0 ≤ p) (hp : p < 1 / 2) :
    (∃ L : ℝ, Tendsto (fun N : ℕ => capUnitaryN (erasureChannel p) N / N) atTop (𝓝 L) ∧
      L ≤ 1 - 2 * p) ∧
    ∀ N : ℕ, 1 ≤ N →
      coherentInfo (((2 : ℂ) ^ N)⁻¹ • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ))
        (tensorPow N (erasureChannel p)) = N * (1 - 2 * p) := by sorry

end QCapNoEncoding
