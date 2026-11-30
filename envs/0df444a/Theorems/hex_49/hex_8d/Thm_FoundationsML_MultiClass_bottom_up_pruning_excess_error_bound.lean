-- Prove2me | Theorems.hex_49.hex_8d.Thm_FoundationsML_MultiClass_bottom_up_pruning_excess_error_bound
-- name    : FoundationsML.MultiClass.bottom_up_pruning_excess_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:35:16.637073+00:00
-- url     : https://prove2.me/theorems/498dd26c-1919-5940-a769-1e0c11999676
-- title:
--   Excess generalization error of bottom-up pruning over the optimal pruning (Kearns–Mansour 1998, core of Theorem 5, eqs. (15)–(28))
-- statement:
--   This is the core estimate of Theorem 5 of Kearns and Mansour, *A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization* (ICML 1998): the excess generalization error of the bottom-up pruning $T^*$ over the optimal pruning $T_{\mathrm{opt}}$.
--
--   The setting is that of `bottom_up_pruning_excess_error_sum_bound`. Let $v$ range over the nodes $V=\{v_1,\dots,v_t\}$ of $T_{\mathrm{opt}}$ at which the algorithm prunes. For each such $v$:
--
--   1. $p_v$ is the probability of reaching $v$, and $m_v>0$ the number of sample points reaching $v$;
--   2. $\ell_v\in[0,\ell_{\mathrm{opt}}]$ is the depth of $v$ and $s_v\ge1$ the size of the subtree $T^*_v$;
--   3. $r_v=(\ell_v+s_v)\log n+\log(m/\delta)$;
--   4. $\epsilon_v(\emptyset)$ and $\epsilon_v(T^*_v)$ are the local true errors of the best leaf and of $T^*_v$ at $v$, and $\hat\epsilon_v(\emptyset)$ and $\hat\epsilon_v(T^*_v)$ their local empirical errors.
--
--   Assume the hypotheses of `bottom_up_pruning_excess_error_sum_bound` (in particular the event of Lemma 4), and the following:
--
--   1. the deviation events of Lemma 1:
--   $$
--   \epsilon_v(\emptyset)-\hat\epsilon_v(\emptyset)\le\sqrt{\frac{(\ell_v+1)\log n+\log(m/\delta)}{m_v}},\qquad \hat\epsilon_v(T^*_v)-\epsilon_v(T^*_v)\le\sqrt{\frac{r_v}{m_v}};
--   $$
--   2. the pruning rule (1) with penalty $\alpha=c\sqrt{r_v/m_v}$ for a constant $c\ge0$ (equation (3)), which gives $\hat\epsilon_v(\emptyset)\le\hat\epsilon_v(T^*_v)+c\sqrt{r_v/m_v}$ at every pruned node.
--
--   Then the excess error $\epsilon(T^*)-\epsilon_{\mathrm{opt}}=\sum_{v\in V}\bigl(\epsilon_v(\emptyset)-\epsilon_v(T^*_v)\bigr)p_v$ (equation (15)) satisfies
--   $$
--   \sum_{v\in V}\bigl(\epsilon_v(\emptyset)-\epsilon_v(T^*_v)\bigr)p_v\le(2+c)\left(\frac{12\log(s_{\mathrm{opt}}/\delta)\,s_{\mathrm{opt}}}{m}+\frac2m\sqrt{s_{\mathrm{opt}}\bigl((1+\ell_{\mathrm{opt}})\log n+\log(m/\delta)\bigr)\,m\,\ell_{\mathrm{opt}}}\right).
--   $$
--
--   Thus the excess error is $O\bigl((\log(s_{\mathrm{opt}}/\delta)+\ell_{\mathrm{opt}}\sqrt{\log n+\log(m/\delta)})\sqrt{s_{\mathrm{opt}}/m}\bigr)$ (equation (28)).
--
--   **Formalization Note** The source ignores the constant in the penalty and writes the factor $4$; here the constant $c$ is explicit, and the factor $4$ corresponds to $c=2$. The probabilistic events (Lemmas 1 and 4) and the identity (15) are taken as hypotheses.
-- source:
--   Kearns and Mansour, A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization, ICML 1998, https://www.cis.upenn.edu/~mkearns/papers/pruning.pdf, Section 4: pruning rule (1) with penalty (3), notation (14), equations (15)-(18) and (21)-(27), Theorem 5, pp. 5-13

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem bottom_up_pruning_excess_error_bound {ι : Type*} (V : Finset ι) (m n δ t sopt lopt : ℝ) (hm : 0 < m) (hn : 1 ≤ n)
    (hδ : 0 < δ) (hδm : δ ≤ m) (hδt : δ ≤ t) (hts : t ≤ sopt) (hlo : 0 ≤ lopt)
    (hV : (V.card : ℝ) ≤ t)
    (p mv l sz : ι → ℝ)
    (hp : ∀ v ∈ V, 0 ≤ p v) (hmv : ∀ v ∈ V, 0 < mv v) (hl : ∀ v ∈ V, 0 ≤ l v)
    (hlopt : ∀ v ∈ V, l v ≤ lopt) (hsz : ∀ v ∈ V, 1 ≤ sz v) (hszsum : ∑ v ∈ V, sz v ≤ sopt)
    (hmsum : ∑ v ∈ V.filter (fun v => 12 * Real.log (t / δ) / m < p v), mv v ≤ m * lopt)
    (c : ℝ) (hc : 0 ≤ c) (e0 e0h eT eTh : ι → ℝ) :
    let r : ι → ℝ := fun v => (l v + sz v) * Real.log n + Real.log (m / δ)
    (∀ v ∈ V, r v ≤ mv v) →
    (∀ v ∈ V, 12 * Real.log (t / δ) / m < p v → p v < 2 * mv v / m) →
    -- Lemma 1 for the best leaf at `v` (path complexity `(ℓ_v + 1) log n`)
    (∀ v ∈ V, e0 v - e0h v ≤ Real.sqrt (((l v + 1) * Real.log n + Real.log (m / δ)) / mv v)) →
    -- Lemma 1 for the subtree `T*_v`
    (∀ v ∈ V, eTh v - eT v ≤ Real.sqrt (r v / mv v)) →
    -- pruning rule (1) with penalty `α = c √(r_v / m_v)`
    (∀ v ∈ V, e0h v ≤ eTh v + c * Real.sqrt (r v / mv v)) →
    ∑ v ∈ V, (e0 v - eT v) * p v ≤
      (2 + c) * (12 * Real.log (sopt / δ) * sopt / m +
        2 / m * Real.sqrt (sopt * ((1 + lopt) * Real.log n + Real.log (m / δ)) * (m * lopt))) := by sorry

end FoundationsML.MultiClass
