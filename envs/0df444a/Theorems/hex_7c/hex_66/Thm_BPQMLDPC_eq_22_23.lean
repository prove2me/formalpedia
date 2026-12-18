-- Prove2me | Theorems.hex_7c.hex_66.Thm_BPQMLDPC_eq_22_23
-- name    : BPQMLDPC.eq_22_23
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:41.035362+00:00
-- url     : https://prove2.me/theorems/7c6689ca-e16f-52c8-a64f-d565ff041fd9
-- title:
--   Eqs. (22)-(23) — irregular half-iteration fidelity bounds
-- statement:
--   Let $q$ be prime, $\eta,\gamma$ finitely supported edge-perspective degree distributions, $W$ a symmetric $q$-ary PSC and $t\ge0$. On the irregular computation tree,
--   $$1+(q-1)F_{\gamma,\eta}(W_t^{\boxplus})\le\gamma\big(1+(q-1)F_{\gamma,\eta}(W_t)\big)\qquad(22)$$
--   and
--   $$F_{\gamma,\eta}(W_{t+1})\le F(W)\,\eta\big((q-1)F_{\gamma,\eta}(W_t^{\boxplus})\big)\le F(W)\,\eta\big(\gamma(1+(q-1)F_{\gamma,\eta}(W_t))-1\big)\qquad(23),$$
--   with $\eta(x)=\sum_i\eta_ix^{i-1}$, $\gamma(x)=\sum_j\gamma_jx^{j-1}$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: finite-support degree distributions → finitely supported `ℕ →₀ ℝ`, nonnegative, summing to one, no mass at degree 0 (`IsDegDist`); reason: L(x) = Σ_{i≥1} L_i x^i with L(1) = 1 (p. 31); every edge-perspective η arises from some L
--   - encoding: E_{D_t} E_{A_t|D_t} over the random degree tree → finite sum over degree trees with degrees bounded by the largest degree in the supports, weighted by the product of η-, γ-probabilities, times the uniform trajectory average; reason: trees with other degrees have probability 0
--   - reading: check nodes of degree j = 1 (allowed: P(x) = Σ_{j≥1} P_j x^j, p. 31) for which the p. 18 check recursion is not defined → the p. 18 formula applied with j = 1, i.e. the operator q·1{c = 0} (fidelity 0, optimal error 0); reason: the paper counts q^{j−2} admissible tuples, which presumes j ≥ 2; applying its formula literally is the only reading available, and when γ_1 = 0 nothing changes
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Eqs. (22)-(23), p. 32

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Eqs. (22)–(23), p. 32 (fidelity evolution on an irregular tree): for
edge-perspective degree distributions `η, γ` with finite support and every `t`,
`1 + (q − 1)F_{γ,η}(W_t^⊞) ≤ Σ_j γ_j (1 + (q − 1)F_{γ,η}(W_t))^{j−1} = γ(1 + (q − 1)F_{γ,η}(W_t))`
and
`F_{γ,η}(W_{t+1}) ≤ F(W) η((q − 1)F_{γ,η}(W_t^⊞)) ≤ F(W) η(γ(1 + (q − 1)F_{γ,η}(W_t)) − 1)`. -/
theorem eq_22_23 {q : ℕ} [NeZero q] (hq : q.Prime) (η γ : ℕ →₀ ℝ) (hη : IsDegDist η)
    (hγ : IsDegDist γ) {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) (t : ℕ) :
    1 + ((q : ℝ) - 1) * irrCheckFid η γ ψ t ≤ genPoly γ (1 + ((q : ℝ) - 1) * irrFid η γ ψ t) ∧
      irrFid η γ ψ (t + 1) ≤ chanFid (pureChan ψ) * genPoly η (((q : ℝ) - 1) * irrCheckFid η γ ψ t) ∧
      chanFid (pureChan ψ) * genPoly η (((q : ℝ) - 1) * irrCheckFid η γ ψ t) ≤
        chanFid (pureChan ψ) * genPoly η (genPoly γ (1 + ((q : ℝ) - 1) * irrFid η γ ψ t) - 1) := by sorry

end BPQMLDPC
