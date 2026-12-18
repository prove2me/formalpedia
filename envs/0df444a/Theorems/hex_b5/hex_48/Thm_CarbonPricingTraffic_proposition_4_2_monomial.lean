-- Prove2me | Theorems.hex_b5.hex_48.Thm_CarbonPricingTraffic_proposition_4_2_monomial
-- name    : CarbonPricingTraffic.proposition_4_2_monomial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:48:06.170388+00:00
-- url     : https://prove2.me/theorems/b5489a07-334b-589c-9968-0557e9b43da3
-- title:
--   Edge-separable monomial externalities $a_e x_e^{\kappa}$ have convex homogeneous potentials
-- statement:
--   Let $P$ be a finite set of paths and $E$ a finite set of edges, with nonnegative incidence weights $\delta_{e,k}\ge0$ (typically $\delta_{e,k}=1$ if path $k$ uses edge $e$ and $0$ otherwise). The load of edge $e$ under a flow $x\in\mathbb R^P_{\ge0}$ is
--   $$
--   \ell_e(x)=\sum_{k\in P}\delta_{e,k}\,x_k .
--   $$
--   Let $a_e\ge0$, $\kappa\ge0$, and consider the edge-separable monomial externalities $g_e(\ell)=a_e\,\ell^{\kappa}$, aggregated along paths:
--   $$
--   g_k(x)=\sum_{e\in E}\delta_{e,k}\,a_e\,\ell_e(x)^{\kappa}.
--   $$
--   Then the function
--   $$
--   \Psi(x)=\sum_{e\in E}\frac{a_e}{\kappa+1}\,\ell_e(x)^{\kappa+1}
--   $$
--   satisfies:
--
--   1. $\Psi$ is a convex potential of $g$ on $\mathbb R^P_{\ge0}$, i.e. it is differentiable and convex there with $\nabla\Psi=g$;
--   2. $\Psi$ is positively homogeneous of degree $\kappa+1$;
--   3. $g$ is positively homogeneous of degree $\kappa$;
--   4. $\Psi\ge0$ on $\mathbb R^P_{\ge0}$.
--
--   These are the simplest externality functions satisfying the hypotheses of Proposition 4.2, and they are the inputs of Corollaries 4.2 and 4.3 (for example emissions growing polynomially with the edge load).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 21, sentence after the definition of positive homogeneity and before Proposition 4.2 ('The simplest examples of such functions are edge-separable monomial externalities of the form g_e(x_e) = a_e x_e^κ')

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Edge-separable monomial externalities have convex homogeneous potentials** (the example after
Proposition 4.2 in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 21: "The simplest examples of such functions are edge-separable monomial
externalities of the form `g_e(x_e) = a_e · x_e^κ`"). Let `δ_{e,k} ≥ 0` be edge–path incidence weights
(`δ_{e,k} = 1` if path `k` uses edge `e`), so that the load of edge `e` is `ℓ_e(x) = ∑_k δ_{e,k} x_k`,
let `a_e ≥ 0` and `κ ≥ 0`, and let the path externalities be `g_k(x) = ∑_e δ_{e,k} a_e ℓ_e(x)^κ`. Then
`Ψ(x) = ∑_e a_e / (κ + 1) · ℓ_e(x)^{κ+1}` is a convex potential of `g` on `ℝ^P_{≥0}`, it is nonnegative
and positively homogeneous of degree `κ + 1`, and `g` is positively homogeneous of degree `κ`. -/
theorem proposition_4_2_monomial {ι E : Type} [Fintype ι] [Fintype E] (δ : E → ι → ℝ)
    (hδ : ∀ e k, 0 ≤ δ e k) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (κ : ℝ) (hκ : 0 ≤ κ) :
    IsConvexPotential (Set.Ici 0)
        (fun x : ι → ℝ => ∑ e, a e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1))
        (fun x k => ∑ e, δ e k * (a e * (∑ l, δ e l * x l) ^ κ)) ∧
      PosHomogeneous (fun x : ι → ℝ => ∑ e, a e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1)) (κ + 1) ∧
      PosHomogeneous (fun (x : ι → ℝ) (k : ι) => ∑ e, δ e k * (a e * (∑ l, δ e l * x l) ^ κ)) κ ∧
      ∀ x ∈ Set.Ici (0 : ι → ℝ), 0 ≤ ∑ e, a e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1) := by sorry

end CarbonPricingTraffic
