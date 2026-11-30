-- Prove2me | Theorems.hex_92.hex_1a.Thm_TFIMPhaseDiagram_Classical_theorem_13_ate
-- name    : TFIMPhaseDiagram.Classical.theorem_13_ate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:08:41.795369+00:00
-- url     : https://prove2.me/theorems/921ae344-1276-55db-ba40-c86209d181ac
-- title:
--   Theorem 13 (ATE part): all-tilt covariance implies approximate tensorization
-- statement:
--   Let $n,N\ge1$ and let $\mu=\bigotimes_{i=1}^n\mu_i$, where each $\mu_i$ is a Borel probability measure on the unit sphere $S^{N-1}\subset\mathbb R^N$. Let $J\in\mathbb R^{n\times n}$ be positive semidefinite, and let $\nu$ be the probability measure on $(S^{N-1})^n$ with
--
--   $$\frac{d\nu}{d\mu}(x)\propto\exp\Big(\frac12\sum_{i,j}J_{ij}\langle x_i,x_j\rangle\Big).$$
--
--   Suppose that for every $i$ and every $w\in\mathbb R^N$ the linear tilt $T_w\mu_i$, with density proportional to $e^{\langle w,x\rangle}$, has covariance operator norm at most $\rho$, and that $\|J\|_{\rm op}\,\rho<1$. Then $\nu$ satisfies approximate tensorization of entropy with constant $C=\frac{1}{1-\|J\|_{\rm op}\rho}$:
--
--   $$\operatorname{Ent}_\nu(f)\le C\sum_{i=1}^n\mathbb E_\nu\Big[\operatorname{Ent}_{\nu(\cdot\mid X_{-i})}(f)\Big]$$
--
--   for every nonnegative, integrable, measurable $f$.
--
--   This is the first (ATE) half of Theorem 13. Together with the general fact that ATE with constant $C$ makes block Glauber dynamics contract KL divergence by $1-1/(Cn)$ (`ate_glauber_contraction`), it yields the full theorem. The source proves it by stochastic localization driven by $(J\otimes I_N)^{1/2}$, using the trickle-down covariance bound and entropic stability.
--
--   **Formalization Note** Covariance operator norms are suprema of directional variances, and entropies take values in $[0,\infty]$, exactly as in the statement of Theorem 13.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed p.8 = PDF p.8, Theorem 13 (ATE clause); proof on pp.30–31 (Appendix, Proof of Theorem 13)

import Definitions.hex_64.hex_de.Def_TFIMPhaseDiagram_Classical_entropy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical
theorem theorem_13_ate (n N : ℕ) (hn : 0 < n) (hN : 0 < N)
    (μ : Fin n → Measure (Sphere N)) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.PosSemidef)
    (ρ : ℝ) (hsemi : ∀ i (w : EuclideanSpace ℝ (Fin N)),
      sphereCovNorm (tilt (μ i) (fun x => dot w x.val)) ≤ ρ)
    (hsub : realOpNorm J * ρ < 1) :
    ATE (tilt (Measure.pi μ) (sphereInteraction J)) (1 / (1 - realOpNorm J * ρ)) := by sorry
end TFIMPhaseDiagram.Classical
