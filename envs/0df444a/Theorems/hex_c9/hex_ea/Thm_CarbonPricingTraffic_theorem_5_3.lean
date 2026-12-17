-- Prove2me | Theorems.hex_c9.hex_ea.Thm_CarbonPricingTraffic_theorem_5_3
-- name    : CarbonPricingTraffic.theorem_5_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:35:47.586391+00:00
-- url     : https://prove2.me/theorems/c9eadb55-ee88-5d75-96bc-7c206db92ccc
-- title:
--   Theorem 5.3 — a market equilibrium and the closed interval of market equilibrium prices are computable in polynomial time
-- statement:
--   (1) There is a polynomial-time Turing machine that, given a feasible tradable credit scheme $(B,g)$ with rational data on a rational Section 5 network, outputs a rational price $\lambda$ and a rational commodity–edge flow $X$ such that $X$ is the commodity–edge flow of a path flow $x$ with $(x,\lambda)$ a market equilibrium. (2) There is a polynomial-time Turing machine that outputs rationals $\lambda_{low}$ and either $\lambda_{up}$ or $\infty$ such that the set of market equilibrium prices is exactly $[\lambda_{low},\lambda_{up}]$, respectively $[\lambda_{low},\infty)$ — in particular a closed interval.
--
--   Differences from the source:
--   - encoding: directed graph G = (V, E), commodities I → nodes Fin nV, edges Fin nE with tail/head, commodities Fin nI (PANetwork); reason: every finite network is isomorphic to one indexed by Fin; simple paths are duplicate-free node-simple edge walks
--   - encoding: rational input, polynomial time → binary encodings of the rational data (RatNetwork.encodeWithBudget) and PolyTimeBits: a Mathlib TM2 machine computing the map within a polynomial of the input length; reason: the standard bit-complexity meaning of polynomial time for rational inputs
--   - reading: a market equilibrium (x, λ) can be computed → output λ and the commodity–edge flow X of a path flow x with (x, λ) a market equilibrium; reason: Section 5 represents flows by commodity–edge flows (p. 26); a path flow can have exponentially many entries
--   - encoding: the market equilibrium prices form a closed interval, computable → output lo and hi : Option ℚ with the price set = Icc lo hi or Ici lo; reason: a closed interval of ℝ_{≥0} is [a, b] or [a, ∞); the proof outputs λ_low and λ_up or detects λ_up = ∞
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.3, p. 35

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Theorem 5.3** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 5.3, p. 35). Given a feasible tradable credit scheme
`(B, g)` and separable, piecewise affine, continuous and strictly increasing travel time functions
`τ`, a market equilibrium `(x, λ)` can be computed in polynomial time. The market equilibrium
prices form a closed interval, also computable in polynomial time.

**Formalization Note.** Rational Section 5 networks (edge charges `g_e = ext e ≥ 0`, credits
`B ≥ 0`, feasible: some feasible flow has `G(x) ≤ B`), as in Theorem 5.2. A computed market
equilibrium is a rational price `λ` and a rational commodity–edge flow `X` that is the
commodity–edge flow of a path flow `x` with `(x, λ)` a market equilibrium (path flows can have
exponentially many entries, so the flow is output by its commodity–edge flow, as in Section 5).
The interval is output as rational `λ_low` and either a rational `λ_up` (`[λ_low, λ_up]`) or `∞`
(`[λ_low, ∞)`, closed in `ℝ`); it equals the set of all market equilibrium prices. Both maps are
computed by Turing machines in polynomial time (`PolyTimeBits`). -/
theorem theorem_5_3 :
    (∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∃ (q : ℚ) (X : Fin D.nI × Fin D.nE → ℚ),
          alg (D.encodeWithBudget B) = encRat q ++ encEdgeFlow X ∧
          ∃ x : D.toPANetwork.PFlow,
            (D.toPANetwork.toInst hD).IsMarketEquilibrium D.toPANetwork.tau
              D.toPANetwork.pathExt B x q ∧
            D.toPANetwork.ceFlow x = fun ie => (X ie : ℝ)) ∧
    (∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∃ (lo : ℚ) (hi : Option ℚ),
          alg (D.encodeWithBudget B) = encInterval lo hi ∧
          {s : ℝ | (D.toPANetwork.toInst hD).IsMarketEqPrice D.toPANetwork.tau
              D.toPANetwork.pathExt B s} =
            (match hi with
              | none => Set.Ici (lo : ℝ)
              | some h => Set.Icc (lo : ℝ) (h : ℝ))) := by sorry

end CarbonPricingTraffic
