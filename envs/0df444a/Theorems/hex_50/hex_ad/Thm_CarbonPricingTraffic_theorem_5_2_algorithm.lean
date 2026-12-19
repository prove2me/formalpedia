-- Prove2me | Theorems.hex_50.hex_ad.Thm_CarbonPricingTraffic_theorem_5_2_algorithm
-- name    : CarbonPricingTraffic.theorem_5_2_algorithm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:02:50.237359+00:00
-- url     : https://prove2.me/theorems/50ad70ca-526a-53c0-94ff-bef0676a36c5
-- title:
--   Theorem 5.2 (algorithmic part) — the minimal implementing price is computable in polynomial time
-- statement:
--   Let $G=(V,E)$ be a Section 5 network with rational data (single externality class, separable, piecewise affine, continuous and strictly increasing travel times, constant edge externalities $g_e\ge0$), and let $B\in\mathbb Q_{\ge0}$ be a feasible budget. Let $\lambda^*\in\mathbb Q$ be the minimal price $\lambda\ge0$ such that some $x\in WE(\lambda)$ satisfies $G(x)\le B$; it exists and is rational by `minimal_price_rational`.
--
--   **Theorem 5.2 (algorithmic part).** There is a single deterministic Turing machine that, given the binary encoding of $(G,B)$, outputs the binary encoding of $\lambda^*$ in time polynomial in the input length.
--
--   This is the complexity claim of Theorem 5.2. In the paper it is proved by a binary search over $[0,\hat\lambda+1]$, where $\hat\lambda=\sum_e\tau_e(\sum_i d_i)$. Each step computes an equilibrium for a rational price via a convex quadratic program (Lemma 5.2) and the interval $\Lambda(\mathcal S)$ of its edge state via the linear program (LP$_{\mathcal S}$) (Lemma 5.4). Cramer's rule and Hadamard's inequality bound the number of iterations polynomially.
--
--   **Formalization Note.** Encodings and the machine model are those of `Def_CarbonPricingTraffic_Computation` (`PolyTimeBits`: a Mathlib `TM2` machine on bit strings running in polynomial time). The output requirement is stated for every rational $q$ that is the least element, which is exactly $\lambda^*$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, pp. 32–33, Theorem 5.2 and its proof (binary search with Lemmas 5.2 and 5.4)

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation

namespace CarbonPricingTraffic

/-- **Theorem 5.2, algorithmic part** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Theorem 5.2, p. 32). One Turing machine (`PolyTimeBits`)
maps the binary encoding of every rational Section 5 network with a feasible rational budget
`B ≥ 0` to the binary encoding of the minimal price `λ ≥ 0` with `G(x(λ)) ≤ B`, in time polynomial
in the input length. (The minimal price exists and is rational: `minimal_price_rational`.) -/
theorem theorem_5_2_algorithm :
    ∃ alg : List Bool → List Bool, PolyTimeBits alg ∧
      ∀ (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed), 0 ≤ B →
        (∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) →
        ∀ q : ℚ, IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ D.toPANetwork.WEq hD s, D.toPANetwork.Gx x ≤ B}
            (q : ℝ) →
          alg (D.encodeWithBudget B) = encRat q := by sorry

end CarbonPricingTraffic
