-- Prove2me | Theorems.hex_98.hex_23.Thm_ThinningSprinkling306_ToughCycles_Aux_independentProbability_eq_sum
-- name    : ThinningSprinkling306.ToughCycles.Aux.independentProbability_eq_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:47:36.757147+00:00
-- url     : https://prove2.me/theorems/982364e0-4afa-45fd-8b1e-d764a36d3097
-- title:
--   Independent Bernoulli subset laws as a finite sum
-- statement:
--   Let $U_0,\dots,U_{r-1}$ be independent random subsets of $\{0,\dots,n-1\}$, where $U_i$ is $\bar p_i$-random with $\bar p_i=\max(0,\min(1,p_i))$. For every property $E$ of $r$-tuples of sets,
--
--   $$\Pr\big(E(U_0,\dots,U_{r-1})\big)=\sum_{(S_0,\dots,S_{r-1}):\,E(S)}\ \prod_{i<r}\bar p_i^{\,|S_i|}(1-\bar p_i)^{\,n-|S_i|}.$$
--
--   This turns the product-measure probabilities used for nested and sprinkled samples into explicit finite sums.
--
--   **Formalization Note** The left side is `independentProbability p E`, defined via `Measure.pi` of Mathlib's `setBernoulli` laws.
-- source:
--   Christoph, Hunter, Sudakov, Thinning and Sprinkling (STOC 2027 #306), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/306.pdf, Section 2 (independent random sets $U_0,\dots,U_\ell$), printed p. 4

import Definitions.hex_7b.hex_40.Def_ThinningSprinkling306_ToughCycles_Sampling

namespace ThinningSprinkling306.ToughCycles.Aux

open Classical in
/-- The independent product of Bernoulli subset laws as an explicit finite sum of product weights. -/
theorem independentProbability_eq_sum {n r : ℕ} (p : Fin r → ℝ)
    (E : (Fin r → Finset (Fin n)) → Prop) :
    independentProbability p E =
      ∑ U ∈ Finset.univ.filter E, ∏ i, ((probabilityParameter (p i) : ℝ) ^ (U i).card *
        (1 - (probabilityParameter (p i) : ℝ)) ^ (n - (U i).card)) := by sorry

end ThinningSprinkling306.ToughCycles.Aux
