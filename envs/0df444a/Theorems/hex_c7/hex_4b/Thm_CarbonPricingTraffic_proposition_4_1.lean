-- Prove2me | Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1
-- name    : CarbonPricingTraffic.proposition_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:30.356316+00:00
-- url     : https://prove2.me/theorems/c74b63c7-1ee4-5174-9c9d-730f7179c54a
-- title:
--   Proposition 4.1 (Beckmann et al.): equilibria are the potential minimizers
-- statement:
--   Consider the routing model of Section 2. There are commodities $i\in I$ with finite path sets $\mathcal P_i$ and demands $d_i>0$, and $F$ is the set of feasible flows. Let $c:\mathbb R^P\to\mathbb R^P$ be a cost function with a **convex potential** $\Phi:\mathbb R^P_{\ge0}\to\mathbb R$: $\Phi$ is differentiable on the nonnegative orthant, convex there, and
--   $$
--   \nabla\Phi(x)=c(x)\qquad\text{for all } x\in F .
--   $$
--
--   **Proposition 4.1** (Beckmann, McGuire and Winsten).
--
--   1. A feasible flow $x\in F$ is a Wardrop equilibrium with respect to $c$ if and only if
--   $$
--   \Phi(x)\le\Phi(y)\qquad\text{for all } y\in F .
--   $$
--   2. There exists a Wardrop equilibrium with respect to $c$.
--   3. The set of Wardrop equilibria is convex.
--
--   This is the potential-game characterization of Wardrop equilibria. Applied to $\Phi^\lambda=\Phi+\sum_j\lambda_j\Psi_j$, it underlies Lemma 4.1 (monotonicity of the total externality in the price), Theorem 4.1, and the quadratic program of Lemma 5.2.
--
--   **Formalization Note.** `IsConvexPotential N.feasible Φ c` is the platform's notion: `Φ` is differentiable within the orthant `Set.Ici 0`, its derivative within the orthant at every feasible `x` has partial derivatives `c x`, and `Φ` is convex on the orthant.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Proposition 4.1, p. 18 (citing Beckmann, McGuire, Winsten 1956)

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Proposition 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Proposition 4.1, p. 18; Beckmann, McGuire and Winsten 1956). Let `c`
be a cost function with a convex potential `Φ`. Then a flow `x ∈ F` is a Wardrop equilibrium with
respect to `c` if and only if `x` minimizes `Φ` over `F`. In particular, there exists a Wardrop
equilibrium with respect to `c`, and the set of Wardrop equilibria is convex. -/
theorem proposition_4_1 (N : Inst) (c : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ c) :
    (∀ x ∈ N.feasible, N.IsWardrop c x ↔ ∀ y ∈ N.feasible, Φ x ≤ Φ y) ∧
      (∃ x, N.IsWardrop c x) ∧ Convex ℝ {x | N.IsWardrop c x} := by sorry

end CarbonPricingTraffic
