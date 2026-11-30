-- Prove2me | Theorems.hex_71.hex_9f.Thm_ConsumerMenuComplexity_Independent_expectedUtility_finite
-- name    : ConsumerMenuComplexity.Independent.expectedUtility_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:04.845129+00:00
-- url     : https://prove2.me/theorems/719fef9d-36b0-5995-a92a-2cbfb33c47c5
-- title:
--   Finite expected utility and supplies in $[0,1]$
-- statement:
--   Let $D_1,D_2$ be probability laws on $[0,\infty)$ with finite means and let $M$ be admissible. Then $(a,b)\mapsto u^M(a,b)$ is integrable for $D_1\times D_2$, the expected utility $U_D(M)=\mathbb E_D[u^M]$ (defined as a nonnegative extended expectation) equals the finite real number
--
--   $$U_D(M)=\int u^M(a,b)\,d(D_1\times D_2)(a,b),$$
--
--   and for each item $i$ the expected allocation satisfies $0\le a_i^D(M)\le 1$.
--
--   This holds because $0\le u^M(v)\le v_1+v_2$ by individual rationality, $x\le 1$ and $p\ge0$. It lets objective comparisons be carried out with ordinary real integrals.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, §2-3 (objective and ex-ante caps), PDF p.7-9

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- Finite means make the expected utility a finite real integral; supplies lie in `[0,1]`. -/
theorem expectedUtility_finite (D₁ D₂ : Measure ℝ≥0) [IsProbabilityMeasure D₁]
    [IsProbabilityMeasure D₂]
    (h₁ : Integrable (fun v : ℝ≥0 => (v : ℝ)) D₁) (h₂ : Integrable (fun v : ℝ≥0 => (v : ℝ)) D₂)
    (M : Mechanism) (hM : Admissible M) :
    Integrable (fun p : ℝ≥0 × ℝ≥0 => utility M (typeAt p.1 p.2)) (D₁.prod D₂) ∧
    expectedUtility (productLaw D₁ D₂) M =
      ((∫ p, utility M (typeAt p.1 p.2) ∂(D₁.prod D₂) : ℝ) : EReal) ∧
    (∀ i, 0 ≤ supply (productLaw D₁ D₂) M i ∧ supply (productLaw D₁ D₂) M i ≤ 1) := by sorry

end ConsumerMenuComplexity.Independent
