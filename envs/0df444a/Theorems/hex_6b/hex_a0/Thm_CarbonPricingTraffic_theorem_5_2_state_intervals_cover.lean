-- Prove2me | Theorems.hex_6b.hex_a0.Thm_CarbonPricingTraffic_theorem_5_2_state_intervals_cover
-- name    : CarbonPricingTraffic.theorem_5_2_state_intervals_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:29:27.021002+00:00
-- url     : https://prove2.me/theorems/6ba0da5c-6043-5971-8b68-4efee6397fe7
-- title:
--   Theorem 5.2 (proof): the realised state intervals are closed and cover $\mathbb R_{\ge0}$
-- statement:
--   Consider a network with separable, continuous, strictly increasing piecewise affine travel times and a single class of constant externalities. For an equilibrium $x\in WE(\lambda)$, write $\mathcal S(\lambda)=(S(\lambda),\ell(\lambda))$ for its edge state (active support and active function parts), and $\Lambda(\mathcal S)$ for the state interval of an edge state, i.e. the set of prices $\lambda\ge0$ at which the polyhedron $P(\mathcal S)$ has a point.
--
--   For every price $\lambda\ge0$:
--
--   1. there is an equilibrium $x\in WE(\lambda)$;
--   2. for every $x\in WE(\lambda)$, the state interval of its edge state contains $\lambda$:
--
--   $$\lambda\in\Lambda\big(S(\lambda),\ell(\lambda)\big),$$
--
--   and this interval is closed, of the form $[\lambda_-,\lambda_+]$ or $[\lambda_-,\infty)$.
--
--   Hence the state intervals of realised edge states cover $\mathbb R_{\ge0}$. This is one of the two invariants of the binary search in the proof of Theorem 5.2: every iteration lands in a closed interval on which the equilibrium is affine.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2 (p. 33); Lemmas 5.2-5.4 (pp. 27-30)

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly

namespace CarbonPricingTraffic

/-- **The realised state intervals cover `ℝ_{≥0}`** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 5.2, p. 33: "the (finitely
many) intervals in the set `{Λ(S(λ)) | λ ∈ ℝ_{≥0}}` … cover `ℝ_{≥0}`"). For every price `λ ≥ 0`
there is an equilibrium `x ∈ WE(λ)`, and for every such `x` the state interval of its edge state
`(S(λ), ℓ(λ))` contains `λ` and is a closed interval `[λ₋, λ₊]` or `[λ₋, ∞)`. -/
theorem theorem_5_2_state_intervals_cover (N : PANetwork) (hN : N.WellFormed) (t : ℝ)
    (ht : 0 ≤ t) :
    (∃ x, x ∈ N.WEq hN t) ∧
      ∀ x ∈ N.WEq hN t,
        t ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x) ∧
        ∃ lo ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x),
          N.stateInterval hN (N.activeSupport x t) (N.activeParts x) = Set.Ici lo ∨
            ∃ hi ∈ N.stateInterval hN (N.activeSupport x t) (N.activeParts x),
              N.stateInterval hN (N.activeSupport x t) (N.activeParts x) = Set.Icc lo hi := by sorry

end CarbonPricingTraffic
