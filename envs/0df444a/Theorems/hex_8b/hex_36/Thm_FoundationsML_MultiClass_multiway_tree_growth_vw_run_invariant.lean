-- Prove2me | Theorems.hex_8b.hex_36.Thm_FoundationsML_MultiClass_multiway_tree_growth_vw_run_invariant
-- name    : FoundationsML.MultiClass.multiway_tree_growth_vw_run_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:52:35.134376+00:00
-- url     : https://prove2.me/theorems/8b36f1f6-58f2-50b5-a2f8-3fd62d8cae02
-- title:
--   VW-tree growth maintains $I(T)\le e(|T|)$ when a leaf grows at most $v_\ell$ children (Mansour–McAllester, Lemma 5.1, corrected)
-- statement:
--   This is Lemma 5.1 of Mansour and McAllester, *Boosting with Multi-Way Branching in Decision Trees* (NIPS 1999), for complete runs of the VW-tree growth procedure. The growth step is restricted to at most $v_\ell$ new leaves, the case used later in the paper.
--
--   Fix $\gamma\in(0,1)$ and let $e(n)=\prod_{i=1}^{n-1}(1-\gamma/i)$. A **VW-tree** assigns each node a weight $w\ge0$ and a visitation count $v\ge1$. Only its leaves matter here, and we record the tree as the multiset of pairs $(w_\ell,v_\ell)$ over its leaves, with
--   $$
--   I(T)=\sum_{\ell}e(v_\ell)\,w_\ell,\qquad |T|=\sum_\ell v_\ell .
--   $$
--   The procedure starts from a single leaf of weight $w_0\in[0,1]$ and count $1$. Each iteration:
--
--   1. selects a leaf $\ell$ maximizing $e(v_\ell)w_\ell/v_\ell$ and increments $v_\ell$;
--   2. optionally replaces $\ell$ by $k\le v_\ell$ new leaves (with $v_\ell$ the incremented count), each of count $1$, whose weights $w_1,\dots,w_k\ge0$ satisfy $w_1+\dots+w_k\le e(v_\ell)w_\ell$.
--
--   **Lemma.** Every tree $T$ produced by this procedure satisfies
--   $$
--   I(T)\le e(|T|).
--   $$
--
--   Through Lemmas 5.2–5.4 this is the engine of the paper's main theorem: a $\gamma$-boosting run of the multi-branch tree-growth procedure yields $I(T)\le e(|T|)\le|T|^{-\gamma}$.
--
--   The paper allows any number $k$ of new leaves and claims that growing leaves leaves $|T|$ unchanged. In fact $|T|$ changes by $k-v_\ell$, and for $k>v_\ell$ the invariant can fail: see `multiway_tree_growth_vw_run_invariant_claim`. In the application (Lemma 5.2), a node is expanded only when its count equals its number of children, so the restriction $k\le v_\ell$ costs nothing.
--
--   **Formalization Note** Runs are reflexive–transitive closures of the one-iteration relation. Weights are real rather than rational.
-- source:
--   Mansour and McAllester, Boosting with Multi-Way Branching in Decision Trees, NIPS 12 (1999), pp. 300-306, https://proceedings.nips.cc/paper_files/paper/1999/file/e1696007be4eefb81b1a1d39ce48681b-Paper.pdf, Section 5, VW tree growth procedure and Lemma 5.1 with proof, pp. 304-305; the optional growth step is restricted to k <= v_l new leaves, which is the case used in Lemma 5.2

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem multiway_tree_growth_vw_run_invariant (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : w₀ ≤ 1) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    -- a VW-tree is represented by the multiset of its leaves `(weight w_l, visitation count v_l)`;
    -- `I(T) = ∑_l e(v_l) w_l` and `|T| = ∑_l v_l`
    let I : Multiset (ℝ × ℕ) → ℝ := fun T => (T.map fun q => e q.2 * q.1).sum
    let size : Multiset (ℝ × ℕ) → ℕ := fun T => (T.map Prod.snd).sum
    -- one iteration: visit a leaf maximizing `e(v_l) w_l / v_l`, then optionally replace it by
    -- `k ≤ v_l` new leaves of visitation count 1 whose weights sum to at most `e(v_l) w_l`
    -- (with `v_l` the incremented count)
    let step : Multiset (ℝ × ℕ) → Multiset (ℝ × ℕ) → Prop := fun T T' =>
      ∃ w v R, T = (w, v) ::ₘ R ∧ (∀ q ∈ T, e q.2 * q.1 / q.2 ≤ e v * w / v) ∧
        (T' = (w, v + 1) ::ₘ R ∨
          ∃ ws : Multiset ℝ, (∀ x ∈ ws, 0 ≤ x) ∧ ws.sum ≤ e (v + 1) * w ∧
            Multiset.card ws ≤ v + 1 ∧ T' = R + ws.map fun x => (x, 1))
    ∀ T, Relation.ReflTransGen step {(w₀, 1)} T → I T ≤ e (size T) := by sorry

end FoundationsML.MultiClass
