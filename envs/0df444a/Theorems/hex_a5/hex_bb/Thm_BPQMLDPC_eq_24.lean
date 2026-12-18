-- Prove2me | Theorems.hex_a5.hex_bb.Thm_BPQMLDPC_eq_24
-- name    : BPQMLDPC.eq_24
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:41.076666+00:00
-- url     : https://prove2.me/theorems/a5bb9351-dd9e-5a3e-92e5-7d5a1e39a4c8
-- title:
--   Eq. (24) — $F_{\gamma,\eta}(W_t)^2/4\le P_{\gamma,\eta,t}(W)\le(q-1)F_{\gamma,\eta}(W_t)$; the two irregular success conditions are equivalent
-- statement:
--   Let $q$ be prime, $\eta,\gamma$ finitely supported degree distributions and $W$ a symmetric $q$-ary PSC. For every $t$,
--   $$\frac{F_{\gamma,\eta}(W_t)^2}{4}\le P_{\gamma,\eta,t}(W)\le(q-1)F_{\gamma,\eta}(W_t),$$
--   hence $F_{\gamma,\eta}(W_t)\to0$ if and only if $P_{\gamma,\eta,t}(W)\to0$ (p. 33).
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: finite-support degree distributions → finitely supported `ℕ →₀ ℝ`, nonnegative, summing to one, no mass at degree 0 (`IsDegDist`); reason: L(x) = Σ_{i≥1} L_i x^i with L(1) = 1 (p. 31); every edge-perspective η arises from some L
--   - encoding: Perr(W) of a heralded mixture / tree channel → `optErr`, 1 − the supremum over all POVMs of the uniform-prior success probability; reason: Lemma 18 identifies the paper's Perr with the optimal error, attained by the PGM
--   - reading: check nodes of degree j = 1 (allowed: P(x) = Σ_{j≥1} P_j x^j, p. 31) for which the p. 18 check recursion is not defined → the p. 18 formula applied with j = 1, i.e. the operator q·1{c = 0} (fidelity 0, optimal error 0); reason: the paper counts q^{j−2} admissible tuples, which presumes j ≥ 2; applying its formula literally is the only reading available, and when γ_1 = 0 nothing changes
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Eq. (24), p. 32

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Eq. (24), p. 32: on the irregular computation-tree ensemble,
`F_{γ,η}(W_t)²/4 ≤ P_{γ,η,t}(W) ≤ (q − 1)F_{γ,η}(W_t)` for every `t`; hence (p. 33) the two limits
defining `Reg_BPQM(γ, η)` are equivalent. -/
theorem eq_24 {q : ℕ} [NeZero q] (hq : q.Prime) (η γ : ℕ →₀ ℝ) (hη : IsDegDist η)
    (hγ : IsDegDist γ) {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) :
    (∀ t : ℕ, irrFid η γ ψ t ^ 2 / 4 ≤ irrErr η γ ψ t ∧
      irrErr η γ ψ t ≤ ((q : ℝ) - 1) * irrFid η γ ψ t) ∧
    (Tendsto (irrFid η γ ψ) atTop (𝓝 0) ↔ Tendsto (irrErr η γ ψ) atTop (𝓝 0)) := by sorry

end BPQMLDPC
