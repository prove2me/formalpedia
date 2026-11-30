-- Prove2me | Theorems.hex_79.hex_62.Thm_FoundationsML_MultiClass_bottom_up_pruning_excess_error_sum_bound
-- name    : FoundationsML.MultiClass.bottom_up_pruning_excess_error_sum_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:04:19.978613+00:00
-- url     : https://prove2.me/theorems/7962999c-5506-5b42-a4ea-3599bd33610a
-- title:
--   Bound on the excess-error sum $\Delta=\sum_i\sqrt{r_{v_i}/m_{v_i}}\,p_{v_i}$ of bottom-up pruning (Kearns–Mansour 1998, eqs. (21)–(27))
-- statement:
--   This is the deterministic core of the proof of Theorem 5 in Kearns and Mansour, *A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization* (ICML 1998), equations (21)–(27).
--
--   The bottom-up algorithm prunes a tree $T$ at the nodes $v_1,\dots,v_t$, whose subtrees are disjoint subtrees of the optimal pruning $T_{\mathrm{opt}}$, which has $s_{\mathrm{opt}}$ nodes and depth $\ell_{\mathrm{opt}}$. Let $m$ be the sample size, $n$ the number of possible node tests, and $\delta\in(0,m]$ the confidence parameter. For a pruned node $v$:
--
--   1. $p_v$ is the probability of reaching $v$;
--   2. $m_v>0$ is the number of sample points reaching $v$;
--   3. $\ell_v\in[0,\ell_{\mathrm{opt}}]$ is the depth of $v$ and $s_v\ge0$ the size of the pruned subtree at $v$;
--   4. the complexity term is
--   $$
--   r_v=(\ell_v+s_v)\log n+\log(m/\delta).
--   $$
--
--   The excess error of the pruning is controlled by
--   $$
--   \Delta=\sum_{i=1}^t\sqrt{\frac{r_{v_i}}{m_{v_i}}}\;p_{v_i}.
--   $$
--
--   **Theorem.** Assume:
--
--   1. $\delta\le t\le s_{\mathrm{opt}}$, $n\ge1$, $\ell_{\mathrm{opt}}\ge0$;
--   2. $r_v\le m_v$ for every pruned node;
--   3. $\sum_vs_v\le s_{\mathrm{opt}}$;
--   4. the nodes with $p_v>12\log(t/\delta)/m$ have $\sum m_v\le m\,\ell_{\mathrm{opt}}$;
--   5. the event of Lemma 4 holds: every node with $p_v>12\log(t/\delta)/m$ has $p_v<2\hat p_v=2m_v/m$.
--
--   Then
--   $$
--   \Delta\le\frac{12\log(s_{\mathrm{opt}}/\delta)\,s_{\mathrm{opt}}}{m}+\frac2m\sqrt{s_{\mathrm{opt}}\bigl((1+\ell_{\mathrm{opt}})\log n+\log(m/\delta)\bigr)\cdot m\,\ell_{\mathrm{opt}}} .
--   $$
--
--   Since Lemma 4 holds with probability at least $1-\delta$, this gives $\Delta=O\bigl((\log(s_{\mathrm{opt}}/\delta)+\ell_{\mathrm{opt}}\sqrt{\log n+\log(m/\delta)})\sqrt{s_{\mathrm{opt}}/m}\bigr)$, which is the main estimate behind Theorem 5: the pruning is near-optimal in generalization error.
--
--   **Formalization Note** $\log$ is the natural logarithm. Hypotheses 2–4 are the facts the source uses in this step: $\sqrt{r_v/m_v}\le1$; the pruned subtrees are disjoint subtrees of $T_{\mathrm{opt}}$; and examples reaching different nodes at the same level are disjoint.
-- source:
--   Kearns and Mansour, A Fast, Bottom-Up Decision Tree Pruning Algorithm with Near-Optimal Generalization, ICML 1998, https://www.cis.upenn.edu/~mkearns/papers/pruning.pdf, Section 4, proof of Theorem 5: equations (21)-(27), pp. 12-13, with Lemma 4 (p. 12)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem bottom_up_pruning_excess_error_sum_bound {ι : Type*} (V : Finset ι) (m n δ t sopt lopt : ℝ) (hm : 0 < m) (hn : 1 ≤ n)
    (hδ : 0 < δ) (hδm : δ ≤ m) (hδt : δ ≤ t) (hts : t ≤ sopt) (hlo : 0 ≤ lopt) (hV : (V.card : ℝ) ≤ t)
    (p mv l sz : ι → ℝ)
    (hp : ∀ v ∈ V, 0 ≤ p v) (hmv : ∀ v ∈ V, 0 < mv v) (hl : ∀ v ∈ V, 0 ≤ l v)
    (hlopt : ∀ v ∈ V, l v ≤ lopt) (hsz : ∀ v ∈ V, 0 ≤ sz v) (hszsum : ∑ v ∈ V, sz v ≤ sopt)
    (hmsum : ∑ v ∈ V.filter (fun v => 12 * Real.log (t / δ) / m < p v), mv v ≤ m * lopt) :
    -- `r_v = (ℓ_v + s_v) log n + log (m/δ)` is the complexity term of node `v`
    let r : ι → ℝ := fun v => (l v + sz v) * Real.log n + Real.log (m / δ)
    (∀ v ∈ V, r v ≤ mv v) →
    -- Lemma 4 event: every node with `p_v > 12 log(t/δ)/m` has `p_v < 2 p̂_v = 2 m_v / m`
    (∀ v ∈ V, 12 * Real.log (t / δ) / m < p v → p v < 2 * mv v / m) →
    ∑ v ∈ V, Real.sqrt (r v / mv v) * p v ≤
      12 * Real.log (sopt / δ) * sopt / m +
        2 / m * Real.sqrt (sopt * ((1 + lopt) * Real.log n + Real.log (m / δ)) * (m * lopt)) := by sorry

end FoundationsML.MultiClass
