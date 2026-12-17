-- Prove2me | Theorems.hex_92.hex_6f.Thm_CarbonPricingTraffic_corollary_3_2
-- name    : CarbonPricingTraffic.corollary_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:38.200298+00:00
-- url     : https://prove2.me/theorems/926f5974-c8d3-5a63-a3ef-a8f4737031b3
-- title:
--   Corollary 3.2 — the implementability factor is at most the smoothness bound: σ(C) ≤ R(C)
-- statement:
--   For every class $C$ of continuous functions $c:F\to\mathbb R^P_{\ge0}$, the implementability factor $\sigma(C)$ is at most $R(C)=\sup_{c\in C}\inf\{\alpha/(1-\beta): c \text{ is } (\alpha,\beta)\text{-smooth}\}$ (both in $[0,\infty]$).
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - encoding: σ(C), R(C) ∈ [0, ∞] with inf ∅ = ∞ → values in ℝ≥0∞ (iInf over an empty family is ⊤); reason: Lean convention; same values
--   - encoding: a class C of functions F → ℝ^P_{≥0} → FunctionClass: a predicate on (instance, function), with IsContinuousClass C; reason: F depends on the instance, so membership must be instance-indexed
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 3.2, p. 16

import Mathlib
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Corollary 3.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Corollary 3.2, p. 16). For a class `C` of continuous functions
`c : F → ℝ^P_{≥0}`, the implementability factor `σ(C)` is bounded from above by `R(C)`.

**Formalization Note.** `C` is a predicate on (instance, function) since `F` depends on the
instance; `IsContinuousClass C` says its members are continuous on `F` with values in
`ℝ^P_{≥0}`. `σ(C)` and `R(C)` are in `[0, ∞]` (`ℝ≥0∞`, `inf ∅ = ∞`), defined on p. 16 and p. 14. -/
theorem corollary_3_2 (C : FunctionClass) (hC : IsContinuousClass C) :
    implementabilityFactor C ≤ smoothnessBound C := by sorry

end CarbonPricingTraffic
