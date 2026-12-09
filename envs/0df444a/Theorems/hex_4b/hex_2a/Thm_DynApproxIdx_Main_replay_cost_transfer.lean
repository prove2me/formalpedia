-- Prove2me | Theorems.hex_4b.hex_2a.Thm_DynApproxIdx_Main_replay_cost_transfer
-- name    : DynApproxIdx.Main.replay_cost_transfer
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:28:30.095951+00:00
-- url     : https://prove2.me/theorems/4b2a581d-5b0f-5e4a-b6e1-d7505de5bae0
-- title:
--   Uniform conversion of two fixed-scale RAM charges, including initialization, to external index budgets
-- statement:
--   Let $n$ be the size parameter at an external operation, with $2^k\le s,t\le 2n$, $k\ge1$, and $c_0>1$. Suppose the two-copy charges use $c_0,e_0$ and a common bookkeeping factor $D(\log_2 n)^p$, $D\ge0$. The live scale is $s$ and the rebuilding scale is $t$. At initialization the charge includes $2^k$ times the two update terms; otherwise this multiplier equals one. The query term is charged at the live scale, with exactly the pattern and output charges of the external operation.
--
--   Both replay charges are bounded by the external time and space budgets with
--   $$c=4c_0,\qquad e=e_0+p,\qquad C=8D\,2^{e_0}.$$
--   Thus a single choice of exponential base and logarithmic exponent covers all admissible scales, all four query types, and the initial padded rebuild.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF 58–59), proof of Lemma 3.4. Time and success probability, lines 2286–2303; §3.2, pp. 15–16, for space. The displayed constants are an explicit sufficient choice.

import Definitions.hex_ad.hex_26.Def_DynApproxIdx_Main_ReplayWork

namespace DynApproxIdx.Main

theorem replay_cost_transfer (c₀ : ℝ) (hc₀ : 1 < c₀) (e₀ p : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (k : ℕ) (hk : 1 ≤ k) (σ : List Op) (j s t : ℕ)
    (hs : 2 ^ k ≤ s ∧ s ≤ 2 * nAt k σ j) (ht : 2 ^ k ≤ t ∧ t ≤ 2 * nAt k σ j) :
    let C := 8 * D * (2 : ℝ) ^ e₀
    replayTime c₀ e₀ p D k σ j s t ≤ timeBound (4*c₀) (e₀+p) C k σ j ∧
    replaySpace c₀ e₀ p D k σ j s t ≤ spaceBound (4*c₀) (e₀+p) C k σ j := by sorry

end DynApproxIdx.Main
