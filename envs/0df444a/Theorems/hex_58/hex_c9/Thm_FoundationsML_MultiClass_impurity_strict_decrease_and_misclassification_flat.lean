-- Prove2me | Theorems.hex_58.hex_c9.Thm_FoundationsML_MultiClass_impurity_strict_decrease_and_misclassification_flat
-- name    : FoundationsML.MultiClass.impurity_strict_decrease_and_misclassification_flat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:06:25.578139+00:00
-- url     : https://prove2.me/theorems/58c95251-f2dc-48a9-9deb-9f4d28e20fdd
-- title:
--   Entropy and Gini strictly decrease under informative splits; misclassification impurity can stay flat
-- statement:
--   This formalizes the comparison in Section 9.3.3 between the piecewise-linear misclassification impurity and the strictly concave entropy and Gini impurities.
--
--   Consider a node split into two children receiving fractions $\eta$ and $1-\eta$ of the points, with $0<\eta<1$, and let $p^-,p^+\in[0,\infty)^k$ be the children's class-frequency vectors, so that the parent's vector is $p=\eta p^-+(1-\eta)p^+$. Write $F_{\rm ent}(p)=-\sum_l p_l\log_2p_l$ and $F_{\rm Gini}(p)=\sum_lp_l(1-p_l)$.
--
--   1. **Strict decrease for Gini.** If $p^-\ne p^+$, then $F_{\rm Gini}(p)>\eta F_{\rm Gini}(p^-)+(1-\eta)F_{\rm Gini}(p^+)$.
--   2. **Strict decrease for entropy.** If $p^-\ne p^+$, then $F_{\rm ent}(p)>\eta F_{\rm ent}(p^-)+(1-\eta)F_{\rm ent}(p^+)$.
--   3. **No decrease for misclassification.** In the binary case, write $a$ and $b$ for the fractions of positive points in the two children and $F_{\rm mis}(x)=1-\max(x,1-x)$. If the fraction of positive points stays at most one half in both children ($a,b\le\frac12$), or at least one half in both ($a,b\ge\frac12$), then the decrease in impurity
--   $$
--   \widetilde F=F_{\rm mis}(\eta a+(1-\eta)b)-\big[\eta F_{\rm mis}(a)+(1-\eta)F_{\rm mis}(b)\big]
--   $$
--   is exactly zero, for every $\eta$.
--
--   Items 1 and 2 show that any split which changes the class distribution strictly lowers the entropy and Gini impurities. Item 3 shows that the misclassification criterion can be blind to such splits. This is why the entropy and Gini criteria are typically preferred in practice.
--
--   **Formalization Note** $\log_2$ is `Real.logb 2`, with $0\log_2 0=0$. Items 1 and 2 need only nonnegative frequency vectors, so normalization is not assumed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3 (Decision trees), paragraph after the impurity definitions, p. 226

import Mathlib

namespace FoundationsML.MultiClass

theorem impurity_strict_decrease_and_misclassification_flat {k : ℕ} (pm pp : Fin k → ℝ)
    (hm0 : ∀ l, 0 ≤ pm l) (hp0 : ∀ l, 0 ≤ pp l)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hne : pm ≠ pp) :
    η * ∑ l, pm l * (1 - pm l) + (1 - η) * ∑ l, pp l * (1 - pp l) <
      ∑ l, (η * pm l + (1 - η) * pp l) * (1 - (η * pm l + (1 - η) * pp l)) ∧
    η * (-∑ l, pm l * Real.logb 2 (pm l)) + (1 - η) * (-∑ l, pp l * Real.logb 2 (pp l)) <
      -∑ l, (η * pm l + (1 - η) * pp l) * Real.logb 2 (η * pm l + (1 - η) * pp l) ∧
    (∀ a b : ℝ, ((a ≤ 1 / 2 ∧ b ≤ 1 / 2) ∨ (1 / 2 ≤ a ∧ 1 / 2 ≤ b)) →
      (1 - max (η * a + (1 - η) * b) (1 - (η * a + (1 - η) * b))) -
        (η * (1 - max a (1 - a)) + (1 - η) * (1 - max b (1 - b))) = 0) := by sorry

end FoundationsML.MultiClass
