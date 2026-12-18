-- Prove2me | Theorems.hex_c3.hex_93.Thm_ShortPathDequant_theorem_3_3
-- name    : ShortPathDequant.theorem_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:33.995187+00:00
-- url     : https://prove2.me/theorems/c39315ea-8bcd-55ca-b4e6-df4f5a7c02cc
-- title:
--   Successful-set bound in the correlated-pair regime
-- statement:
--   Fix $k\ge1$ and $\eta\in(0,1)$. For all sufficiently large $n$, every homogeneous degree-$k$ objective $H\not\equiv0$ on $\{-1,1\}^n$ and every optimum $x^*$, the set $S^{\mathrm{ns}}_\eta$ satisfies the following.
--
--   1. $S^{\mathrm{ns}}_\eta\subseteq T_\eta$.
--   2. Every $x\in S^{\mathrm{ns}}_\eta$ has $d_H(x,x^*)\le r^{\mathrm{ns}}_\eta$. In particular $B(x,r^{\mathrm{ns}}_\eta)$ contains an optimum assignment.
--   3. $|S^{\mathrm{ns}}_\eta|\ge2^{\kappa^{\mathrm{ns}}_\eta n-o(n)}$ with $\kappa^{\mathrm{ns}}_\eta=h(q_\eta)$.
--   4. $|B(x,r^{\mathrm{ns}}_\eta)|\le2^{\kappa^{\mathrm{ns}}_\eta n+o(n)}$ for every $x\in\{-1,1\}^n$.
--
--   The $o(n)$ terms depend only on $k$ and $\eta$. Together with a threshold exponent $\gamma$, this gives the exponent $\min\{\gamma,h(q_\eta)\}$ of Theorem 4.1.
--
--   Differences from the source:
--   - encoding: o(n) / for all sufficiently large n → a function g with g(n)/n → 0 and a threshold n₀, both chosen before n and the instance (depending only on k and η); reason: the standard reading of the asymptotic notation; an instance-dependent o(n) would be meaningless
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem 3.3, p. 14–15 (PDF 16–17)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem 3.3** (Successful-set bound in the correlated-pair regime), arXiv:2604.12131v1,
pp. 14–15 (PDF 16–17).

Fix `k ≥ 1` and `η ∈ (0, 1)`. There are `g = o(n)` (depending only on `k, η`) and `n₀` such that
for all `n ≥ n₀`, every homogeneous degree-`k` objective `H ≢ 0` on `{−1, 1}^n` and every optimum
`x*`, the set `S^ns_η` satisfies:
1. `S^ns_η ⊆ T_η`;
2. every `x ∈ S^ns_η` has `d_H(x, x*) ≤ r^ns_η`; in particular `B(x, r^ns_η)` contains an optimum;
3. `|S^ns_η| ≥ 2^{κ^ns_η n − g(n)}` with `κ^ns_η = h(q_η)`;
4. `|B(x, r^ns_η)| ≤ 2^{κ^ns_η n + g(n)}` for every `x ∈ {−1, 1}^n`. -/
theorem theorem_3_3 (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ g : ℕ → ℝ, IsLittleON g ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : HomogPoly n k,
      (∃ x, P.eval x ≠ 0) → ∀ xstar : Cube n, P.eval xstar = Hmin P.eval →
        nsSuccessfulSet k P.eval η xstar ⊆ thresholdSet P.eval η ∧
        (∀ x ∈ nsSuccessfulSet k P.eval η xstar,
          hammingDist x xstar ≤ rNs k n η ∧
            ∃ y ∈ ball x (rNs k n η), P.eval y = Hmin P.eval) ∧
        (2 : ℝ) ^ (h (qEta k η) * n - g n) ≤ (nsSuccessfulSet k P.eval η xstar).card ∧
        ∀ x : Cube n, ((ball x (rNs k n η)).card : ℝ) ≤ 2 ^ (h (qEta k η) * n + g n) := by sorry

end ShortPathDequant
