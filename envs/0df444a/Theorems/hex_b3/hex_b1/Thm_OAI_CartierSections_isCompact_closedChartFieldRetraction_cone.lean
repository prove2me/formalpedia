-- Prove2me | Theorems.hex_b3.hex_b1.Thm_OAI_CartierSections_isCompact_closedChartFieldRetraction_cone
-- name    : OAI.CartierSections.isCompact_closedChartFieldRetraction_cone
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T14:04:04.607662+00:00
-- url     : https://prove2.me/theorems/b3b1677f-7166-55f5-8b71-bd55023b16f7
-- title:
--   On a closed étale chart, the monomial retractions with weights normalized by Σ aᵢwᵢ = 1 (all aᵢ > 0) form a compact set of valuations of the fraction field
-- statement:
--   Let $k$ be an algebraically closed field, $\sigma$ a finite index set, and $\mathfrak m_0 = (x_i)_{i\in\sigma}$ the ideal of the origin in $k[x_\sigma]$. Let $R$ be the localization of $k[x_\sigma]$ at $\mathfrak m_0$, and let $A$ be a Noetherian local domain with fraction field $K$ (all of $k, R, A, K$ in one universe), together with compatible algebra structures $k \to k[x_\sigma] \to R \to A$, such that $R \to A$ is a local homomorphism that is formally unramified and essentially of finite type, and $k[x_\sigma] \to A$ is formally étale.
--
--   For a weight vector $w \in \mathbb R_{\ge 0}^{\sigma}$, the *closed-chart field retraction* $v_w$ (bundle `Def_OAICartierChart`, `closedChartFieldRetraction`) is the valuation of $K$ with values in $\mathbb R \cup \{\infty\}$ obtained as follows: the completion of $A$ at its maximal ideal is identified with the formal power series ring $k[[x_\sigma]]$ (the coordinate $x_i$ going to the image of $X_i$), so every $f \in A$ has a formal expansion; $v_w(f)$ is the least weight $\sum_i w_i d_i$ of an exponent $d$ whose coefficient in that expansion is nonzero ($\infty$ for $f = 0$); this valuation, finite on nonzero elements, is extended to $K$. For $a \in \mathbb R_{\ge 0}^{\sigma}$, `normalizedWeights a` is the set of $w \in \mathbb R_{\ge 0}^{\sigma}$ with $\sum_i a_i w_i = 1$.
--
--   The statement: if every $a_i > 0$, then the image of `normalizedWeights a` under $w \mapsto (x \mapsto v_w(x))$ is a compact subset of the space of functions $K \to \mathbb R \cup \{\infty\}$, with the product (pointwise) topology and the order topology on $\mathbb R \cup \{\infty\}$ (`WithTop ℝ`).
--
--   In the paper this is a one-chart case of the compactness half of Lemma E.2 ("Compactness and uniform centring", p. 65): "The slice $\mathcal Q$ is a compact finite polyhedral complex of monomial valuations on any log resolution adapted to $h$ and the $F_j$. Evaluations of fixed functions are continuous on it." Its proof argues cone by cone: "On a cone with primitive generators $E_i$ the equation $A(v)=\sum_i a_iA(E_i)=1$ cuts out a compact simplex, because $A(E_i)>0$." Here $a_i$ plays the role of the positive discrepancy $A(E_i)$ of the $i$-th ray, and the chart is the local ring $A$ with its formal coordinates. OpenAI's scope note for family 066 describes the Lean result as a local compactness result for one such chart; it does not formalize the gluing over the finitely many cones, the centring estimates (E.8), or the paper's uniform Cartier-section theorem.
--
--   The local instance that makes the origin ideal maximal, needed to state the localization hypothesis, is declared in the bundle under the challenge's name `polynomialOrigin_isMaximal_topology` and switched on in the statement by `attribute [local instance]`; the statement elaborates to the same term as OpenAI's challenge (checked with `pp.all` against a port of OpenAI's modules).
--
--   Source: OpenAI's openai/math, result family 066 ("Bounded klt complements for Fano contractions"), comparator challenge `lean/ComparatorChallenges/CartierChartCompactnessSupport.lean` at commit 3344da5 (the same text as in release 7ef5c0c), published here verbatim apart from the local instance just described. The accompanying preprint is OpenAI, "Uniform Cartier sections for Fano type contractions" (September 25, 2026), [PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026.pdf).
-- source:
--   OpenAI, "Uniform Cartier sections for Fano type contractions" (preprint, September 25, 2026), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026.pdf, p. 65 (Lemma E.2, compactness part, one chart); openai/math (https://github.com/openai/math), result family 066, comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CartierChartCompactnessSupport.lean, Apache License 2.0

import Definitions.hex_2b.hex_56.Def_OAICartierChart

namespace OAI

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace CartierSections
section ClosedChartFieldTopology
universe u
attribute [local instance] OAI.CartierSections.polynomialOrigin_isMaximal_topology

variable {σ k R A K : Type u} [Fintype σ] [Field k] [IsAlgClosed k]
  [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing A]
  [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Algebra (MvPolynomial σ k) R] [Algebra (MvPolynomial σ k) A]
  [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [Algebra R A] [IsScalarTower (MvPolynomial σ k) R A]
  [IsLocalization.AtPrime R (MvPolynomial.idealOfVars σ k)]
  [IsLocalHom (algebraMap R A)] [Algebra.FormallyUnramified R A]
  [Algebra.EssFiniteType R A] [Algebra.FormallyEtale (MvPolynomial σ k) A]

lemma isCompact_closedChartFieldRetraction_cone
    (a : σ → NNReal) (ha : ∀ i, 0 < a i) :
    IsCompact ((fun w : σ → NNReal => fun x : K =>
      closedChartFieldRetraction (σ := σ) (k := k) (R := R) (A := A) w x) ''
      normalizedWeights a) := by
  sorry

end ClosedChartFieldTopology
end CartierSections

end

end OAI
