-- Prove2me | Theorems.hex_d8.hex_5d.Thm_FranklKupavskii2022_EMC_cross_dependent_weighted_bound_large_x
-- name    : FranklKupavskii2022.EMC.cross_dependent_weighted_bound_large_x
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:03:56.548681+00:00
-- url     : https://prove2.me/theorems/d85d1267-303c-4ea8-9728-0526ce53f1ae
-- title:
--   Weighted bound for cross-dependent nested families (Lemma 15, regime $x\ge s/2$)
-- statement:
--   This is Lemma 15 of the paper in the regime $x\ge s/2$, which is the only regime used in the proof of Theorem 14.
--
--   For every $\varepsilon>0$ there is $s_0$ such that the following holds for all $s\ge s_0$. Let $\mathcal F_1\supseteq\mathcal F_2\supseteq\dots\supseteq\mathcal F_{s+1}$ be families of $l$-element subsets of $[m]$ that are **cross-dependent**, i.e. there are no pairwise disjoint $F_1\in\mathcal F_1,\dots,F_{s+1}\in\mathcal F_{s+1}$. Let $t\in\mathbb N$ with $tl\le m$, and let $x,q,\alpha$ be reals with
--   $$\frac s2\le x\le s+1,\qquad 0<q\le s+1,\qquad 0\le\alpha\le1,\qquad |\mathcal F_{s+1}|=\alpha\binom ml,$$
--   $$(\alpha+\varepsilon)\,t\le\frac{sx}{q},\qquad t\ge s+x+1.$$
--   Then
--   $$|\mathcal F_1|+\dots+|\mathcal F_s|+q\,|\mathcal F_{s+1}|\le s\binom ml .$$
--
--   The inequality is the averaging step of the proof of Theorem 14: for a uniformly random $t$-matching $B$ of $l$-sets, the pointwise bound of Lemma 18 penalizes matchings meeting $\mathcal F_{s+1}$ in more than $sx/q$ sets, and the number $|B\cap\mathcal F_{s+1}|$ is concentrated around its mean $\alpha t$.
--
--   **Formalization Note.** The ground set is $[m]=\{1,\dots,m\}$ (`Finset.Icc 1 m`); the families are `Fam 1, …, Fam (s+1)`, with cross-dependence and nestedness as in the platform definitions `CrossDependent` and `Nested`. The hypothesis $x\ge s/2$ replaces the paper's $1\le x$.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Lemma 15 (p. 9) and its proof §4.1–4.2 (pp. 11–13), restricted to x ≥ s/2

import Mathlib
import Definitions.hex_92.hex_eb.Def_FranklKupavskii2022_EMC_CrossDependent
import Definitions.hex_6b.hex_cc.Def_FranklKupavskii2022_EMC_Nested

namespace FranklKupavskii2022.EMC

theorem cross_dependent_weighted_bound_large_x (ε : ℝ) (hε : 0 < ε) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ (m l t : ℕ) (Fam : ℕ → Finset (Finset ℕ)) (x q α : ℝ),
      (∀ i ∈ Finset.Icc 1 (s + 1), Fam i ⊆ (Finset.Icc 1 m).powersetCard l) →
      CrossDependent s Fam → Nested s Fam → t * l ≤ m →
      (s : ℝ) / 2 ≤ x → x ≤ s + 1 → 0 < q → q ≤ s + 1 → 0 ≤ α → α ≤ 1 →
      ((Fam (s + 1)).card : ℝ) = α * (m.choose l : ℝ) →
      (α + ε) * t ≤ s * x / q → (s : ℝ) + x + 1 ≤ t →
      ∑ i ∈ Finset.Icc 1 s, ((Fam i).card : ℝ) + q * (Fam (s + 1)).card ≤
        s * (m.choose l : ℝ) := by sorry

end FranklKupavskii2022.EMC
