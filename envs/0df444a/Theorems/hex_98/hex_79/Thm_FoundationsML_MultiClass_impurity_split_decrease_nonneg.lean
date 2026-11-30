-- Prove2me | Theorems.hex_98.hex_79.Thm_FoundationsML_MultiClass_impurity_split_decrease_nonneg
-- name    : FoundationsML.MultiClass.impurity_split_decrease_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:05:17.712159+00:00
-- url     : https://prove2.me/theorems/987961dc-41ea-4717-8770-0996b0d040bf
-- title:
--   Concave node impurities: splitting never increases impurity, $\widetilde F(n,q)\ge 0$
-- statement:
--   This formalizes the statement of Section 9.3.3 that, because the three node impurity functions are concave, splitting a node never increases the total impurity.
--
--   Let $k\ge1$. Consider a node $n$ split by a question $q$ into children $n_-=n_-(n,q)$ and $n_+=n_+(n,q)$, where a fraction $\eta=\eta(n,q)\in[0,1]$ of the points at $n$ go to $n_-$. Let $p^-=(p_l(n_-))_l$ and $p^+=(p_l(n_+))_l$ be the class distributions of the children; then the class distribution of $n$ is the mixture $p=\eta p^-+(1-\eta)p^+$. For each of the impurities
--
--   $$
--   F_{\rm mis}(p)=1-\max_{l}p_l,\qquad F_{\rm ent}(p)=-\sum_{l=1}^k p_l\log_2 p_l,\qquad F_{\rm Gini}(p)=\sum_{l=1}^k p_l(1-p_l),
--   $$
--
--   the decrease in impurity is nonnegative:
--
--   $$
--   \widetilde F(n,q)=F(n)-\big[\eta F(n_-)+(1-\eta)F(n_+)\big]\ge0 .
--   $$
--
--   This is what guarantees that the greedy decision-tree construction (Figure 9.3) never increases impurity.
--
--   **Formalization Note** The children's class distributions are probability vectors on `Fin k`, the parent's distribution is written explicitly as the mixture $\eta p^-+(1-\eta)p^+$, the maximum is `Finset.sup'`, and $\log_2$ is `Real.logb 2` with $0\log_2 0=0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3 (Decision trees), definitions of the misclassification, entropy and Gini impurities, p. 226

import Mathlib

namespace FoundationsML.MultiClass

theorem impurity_split_decrease_nonneg {k : ℕ} (hk : 0 < k) (pm pp : Fin k → ℝ)
    (hm0 : ∀ l, 0 ≤ pm l) (hm1 : ∑ l, pm l = 1) (hp0 : ∀ l, 0 ≤ pp l) (hp1 : ∑ l, pp l = 1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    η * (1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) pm) +
        (1 - η) * (1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) pp) ≤
      1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun l => η * pm l + (1 - η) * pp l) ∧
    η * (-∑ l, pm l * Real.logb 2 (pm l)) + (1 - η) * (-∑ l, pp l * Real.logb 2 (pp l)) ≤
      -∑ l, (η * pm l + (1 - η) * pp l) * Real.logb 2 (η * pm l + (1 - η) * pp l) ∧
    η * ∑ l, pm l * (1 - pm l) + (1 - η) * ∑ l, pp l * (1 - pp l) ≤
      ∑ l, (η * pm l + (1 - η) * pp l) * (1 - (η * pm l + (1 - η) * pp l)) := by sorry

end FoundationsML.MultiClass
