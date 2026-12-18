-- Prove2me | Theorems.hex_51.hex_28.Thm_ScreeningTollsDamages_lemma_1
-- name    : ScreeningTollsDamages.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:49.97649+00:00
-- url     : https://prove2.me/theorems/512818d7-4707-5852-ae35-ca8fa6614b10
-- title:
--   Lemma 1 — the market-clearing toll mechanism is optimal among undamaged mechanisms for every $\gamma\in[0,1]$
-- statement:
--   Suppose Assumption 1 holds, $s_A, s_B > 0$ and $s_A + s_B \le 1$, and let $c_A^*, c_B^* \ge 0$ be market-clearing tolls. Then for every $\gamma \in [0,1]$ the toll mechanism $\{(A, 1, c_A^*), (B, 1, c_B^*)\}$ is optimal for (O) among feasible mechanisms that do not use damages.
--
--   Differences from the source:
--   - reading: the market-clearing toll mechanism → the toll mechanism with any market-clearing tolls (c_A*, c_B*): nonnegative and allocating exactly s_A and s_B; reason: the tolls are defined by market clearing (p. 14); their existence is asserted in Theorem 1
--   - encoding: deterministic direct mechanism (c, x, y) with the integrals (O) and (S) → measurable toll and quality rules and measurable allocation sets {y = A}, {y = B}; the toll in (O) counts for participating types only (κ(∅) = 0); reason: the integrals in (O) and (S) presuppose measurability; Appendix A (p. 35) gives the outside option toll 0; no instance changes
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Lemma 1, p. 16

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

namespace ScreeningTollsDamages

open Mechanism

/-- **Lemma 1** (arXiv:2508.04456v6, Lemma 1, p. 16). Suppose Assumption 1 holds. Then, for every
`γ ∈ [0, 1]`, the market-clearing toll mechanism is optimal among mechanisms that do not use
damages.

**Formalization Note** Standing assumptions of Section 5 (p. 10): `s_A, s_B > 0`,
`s_A + s_B ≤ 1`. `(c_A^*, c_B^*)` are market-clearing tolls: nonnegative, and the toll mechanism
`{(A, 1, c_A^*), (B, 1, c_B^*)}` allocates the whole supply of both goods. -/
theorem lemma_1 (f : ℝ → ℝ → ℝ) (hf : Assumption1 f) (sA sB : ℝ) (hs : TwoDimSupply sA sB)
    (cA cB : ℝ) (hmc : IsMarketClearing (typeSquare 1) (densityMeasure 1 f) sA sB cA cB) :
    ∀ γ ∈ Set.Icc (0 : ℝ) 1, IsOptimalIn (NoDamage (typeSquare 1)) (typeSquare 1)
      (densityMeasure 1 f) sA sB (fun _ => 1) γ (tollMech cA cB) := by sorry

end ScreeningTollsDamages
