-- Prove2me | Theorems.hex_95.hex_ef.Thm_FoundationsML_MultiClass_lin_q_loss_conditional_risk_minimizer
-- name    : FoundationsML.MultiClass.lin_q_loss_conditional_risk_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:23:55.143684+00:00
-- url     : https://prove2.me/theorems/95eff290-838a-50f7-bf3a-bb4761520a47
-- title:
--   Pointwise minimizer of the $|y-f|^q$ conditional risk is $\frac{p^{1/(q-1)}-(1-p)^{1/(q-1)}}{p^{1/(q-1)}+(1-p)^{1/(q-1)}}$ (Lin; Rifkin–Klautau, Sec. 3.1.2)
-- statement:
--   Let $q>1$ and, for a conditional class probability $p\in(0,1)$ of the label $y=+1$, consider the conditional risk of the score $g\in\mathbb R$ under the loss $|y-f|^q$:
--
--   $$
--   \Phi_p(g)=p\,|1-g|^q+(1-p)\,|{-1}-g|^q .
--   $$
--
--   Define the discrimination function
--
--   $$
--   R(p)=\frac{p^{1/(q-1)}-(1-p)^{1/(q-1)}}{p^{1/(q-1)}+(1-p)^{1/(q-1)}} .
--   $$
--
--   Then:
--
--   1. for every $p\in(0,1)$, $R(p)$ minimizes $\Phi_p$, that is $\Phi_p(R(p))\le\Phi_p(g)$ for all real $g$;
--   2. $R$ is strictly increasing on $[0,1]$.
--
--   This is the result of Lin (1999) quoted by Rifkin and Klautau (Section 3.1.2): the population minimizer of the $q$-th power loss is a strictly increasing transform of the conditional probability, so its sign is the Bayes classifier and comparing the outputs of several one-vs-all scorers ranks the classes by their conditional probabilities. For $q=2$ the minimizer is $R(p)=2p-1$.
--
--   **Formalization Note** Powers are real powers `Real.rpow`; the monotonicity statement is `StrictMonoOn R (Set.Icc 0 1)` (the endpoints give $R(0)=-1$, $R(1)=1$).
-- source:
--   Rifkin and Klautau, In Defense of One-Vs-All Classification, JMLR 5 (2004) 101-141, https://www.jmlr.org/papers/volume5/rifkin04a/rifkin04a.pdf, Section 3.1.2, p. 111 (displayed formula for the asymptotic minimizer of |y - f(x)|^q, q > 1, quoting Lin 1999); the discrimination function is monotone in p

import Mathlib

namespace FoundationsML.MultiClass

theorem lin_q_loss_conditional_risk_minimizer (q : ℝ) (hq : 1 < q) :
    let R : ℝ → ℝ := fun p =>
      (p ^ (1 / (q - 1)) - (1 - p) ^ (1 / (q - 1))) / (p ^ (1 / (q - 1)) + (1 - p) ^ (1 / (q - 1)))
    -- `R p` minimizes the conditional risk `p |1 - f|^q + (1 - p) |-1 - f|^q`
    (∀ p : ℝ, 0 < p → p < 1 → ∀ g : ℝ,
      p * |1 - R p| ^ q + (1 - p) * |(-1) - R p| ^ q ≤ p * |1 - g| ^ q + (1 - p) * |(-1) - g| ^ q) ∧
    -- and is strictly increasing in `p`
    StrictMonoOn R (Set.Icc 0 1) := by sorry

end FoundationsML.MultiClass
