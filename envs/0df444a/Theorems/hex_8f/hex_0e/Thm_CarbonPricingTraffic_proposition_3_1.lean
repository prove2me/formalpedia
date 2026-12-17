-- Prove2me | Theorems.hex_8f.hex_0e.Thm_CarbonPricingTraffic_proposition_3_1
-- name    : CarbonPricingTraffic.proposition_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:59.991058+00:00
-- url     : https://prove2.me/theorems/8f0efb81-b841-5ead-b61e-dc42562e9d4c
-- title:
--   Proposition 3.1 — the implementability factor is at least the price of stability: PoS(C) ≤ σ(C)
-- statement:
--   For every class $C$ of continuous functions $c:F\to\mathbb R^P_{\ge0}$, the price of stability of $C$ (the supremum over instances with travel time function in $C$ of the least equilibrium total travel time divided by the least total travel time, with $0/0=0$) is at most the implementability factor $\sigma(C)$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - encoding: PoS(C), σ(C) ∈ [0, ∞] with 0/0 := 0 → values in ℝ≥0∞, whose division has 0/0 = 0 and r/0 = ⊤ for r > 0; reason: the paper's convention (p. 14); min over equilibria and over F are attained infima
--   - encoding: a class C of functions F → ℝ^P_{≥0} → FunctionClass: a predicate on (instance, function), with IsContinuousClass C; reason: F depends on the instance, so membership must be instance-indexed
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Proposition 3.1, p. 16

import Mathlib
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Proposition 3.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Proposition 3.1, p. 16). For a class `C` of continuous functions
`c : F → ℝ^P_{≥0}`, the implementability factor `σ(C)` is bounded from below by the price of
stability of `C`.

**Formalization Note.** `PoS(C)` (p. 16) is the supremum over instances with travel time
function in `C` of (least equilibrium total travel time)/(least total travel time), in `ℝ≥0∞`
with `0/0 = 0` (the paper's convention, p. 14) and `r/0 = ∞`. `σ(C)` as in Corollary 3.2. -/
theorem proposition_3_1 (C : FunctionClass) (hC : IsContinuousClass C) :
    priceOfStability C ≤ implementabilityFactor C := by sorry

end CarbonPricingTraffic
