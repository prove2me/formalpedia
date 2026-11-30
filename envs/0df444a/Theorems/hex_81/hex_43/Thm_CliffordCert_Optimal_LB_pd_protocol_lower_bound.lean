-- Prove2me | Theorems.hex_81.hex_43.Thm_CliffordCert_Optimal_LB_pd_protocol_lower_bound
-- name    : CliffordCert.Optimal.LB.pd_protocol_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:45.538449+00:00
-- url     : https://prove2.me/theorems/81439732-6c3a-569d-b7c7-5511fe67629a
-- title:
--   Private-coin lower bound for protocols with positive definite encoder outputs
-- statement:
--   Let $d=2^n$, $r=2^q$ with $1\le q\le n$, and $0<\varepsilon\le1/400$. Consider a protocol in the model of Eq. (15): $m$ fixed quantum channels $\Phi_j$ from $n$ to $q$ qubits and a collective acceptance effect $E$, and assume each $\Phi_j(I_d/d)$ is positive definite. If
--   $$m<10^{-5}\,\frac{d^3}{r^2\varepsilon^2},$$
--   then there is a state $\rho$ with $\|\rho-I_d/d\|_1\ge\varepsilon$ whose acceptance probability exceeds that of the maximally mixed state minus $3/10$:
--   $$p(\rho)>p(I_d/d)-\tfrac3{10}.$$
--
--   In particular such a protocol cannot certify the maximally mixed reference at separation $\varepsilon$. The proof chooses the alternative ensemble adapted to the encoders: a random signed combination of the eigen-directions of the aggregate whitened Gram operator with the smallest eigenvalues (at least half of all traceless directions), and bounds the symmetrized $\chi^2$-divergence of the resulting mixture.
-- source:
--   Chen–Doosti–Sweke–Wadhwa, Distributed Quantum Property Testing with Quantum Carrier Pigeons, arXiv:2609.08864, Theorem 5.8 and its proof (Lemmas 5.9–5.11), as cited in Cha–Lee, Distributed Quantum Certification with Clifford Encoders, STOC 2027 submission #226, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/226.pdf, Theorem 4

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem LB.pd_protocol_lower_bound (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 400) (m : ℕ)
    (P : Protocol (Bits n) (Bits q) m)
    (hP : ∀ j, (P.encoder j (maximallyMixed n)).PosDef)
    (hm : (m : ℝ) < (1 / 100000 : ℝ) * (2 : ℝ) ^ (3 * n) / ((2 : ℝ) ^ (2 * q) * ε ^ 2)) :
    ∃ ρ : Mat (Bits n), IsState ρ ∧ ε ≤ WildeQIT.traceNorm (ρ - maximallyMixed n) ∧
      acceptance P (maximallyMixed n) - 3 / 10 < acceptance P ρ := by sorry
end CliffordCert.Optimal
