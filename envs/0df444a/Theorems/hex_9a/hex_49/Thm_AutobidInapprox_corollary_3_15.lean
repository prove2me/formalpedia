-- Prove2me | Theorems.hex_9a.hex_49.Thm_AutobidInapprox_corollary_3_15
-- name    : AutobidInapprox.corollary_3_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:51.540131+00:00
-- url     : https://prove2.me/theorems/9a496320-013a-559d-8bbc-53090452e224
-- title:
--   Corollary 3.15 — deciding whether a non-trivial equilibrium exists (corrected: ε ≤ 1/2)
-- statement:
--   For every constant $\varepsilon\in(0,1/2]$ it is NP-hard to decide, for a plain autobidding instance (rational data, at least one autobidder), whether there exists an autobidding equilibrium whose welfare is at least $(1/2+\varepsilon)$ times the welfare of the optimal allocation: the language of such instances is NP-hard under Karp reductions on valid encodings.
--
--   Differences from the source:
--   - correction: "for any constant ε > 0" → 0 < ε ≤ 1/2; reason: for ε > 1/2 the YES instances are exactly the zero-value instances, a polynomial-time language, so the printed hardness would collapse P and NP. The endpoint ε = 1/2 is not excluded because this argument does not refute it. Excluded cases: ε > 1/2
--   - encoding: "it is NP-hard to decide whether …" → PromiseNPHard of (valid codes with such an equilibrium, valid codes without one); reason: NP-hardness of the decision problem on encoded instances
--   - encoding: an autobidding instance (N = [n], S = [k], values v_ij, bound M) given to an algorithm → Code: n ≥ 1, k, rational M ≥ 1, nonnegative rational values, written in self-delimiting binary; no reserve prices; reason: NP-hardness needs a finite encoding; the reduction outputs rational data
--   - reading: "the optimal allocation" → optAllocWelfare: the supremum of the welfare over all fractional allocations that allocate every item; reason: the PoA benchmark sup_{x*} LWel(x*) of (2)
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Corollary 3.15, p. 17 (PDF 19)

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Corollary 3.15** (arXiv:2602.09110v1, p. 17; corrected: `ε ≤ 1/2`). For every constant
`ε ∈ (0, 1/2]`, it is NP-hard to decide, for a plain instance, whether there exists an autobidding
equilibrium whose welfare is at least `1/2 + ε` times the welfare of the optimal allocation. -/
theorem corollary_3_15 (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    PromiseNPHard
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧
        ∃ m x, c.inst.IsEquilibrium m x ∧ (1 / 2 + ε) * c.inst.optAllocWelfare ≤ c.inst.welfare x}
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧
        ¬ ∃ m x, c.inst.IsEquilibrium m x ∧ (1 / 2 + ε) * c.inst.optAllocWelfare ≤ c.inst.welfare x} := by sorry

end AutobidInapprox
