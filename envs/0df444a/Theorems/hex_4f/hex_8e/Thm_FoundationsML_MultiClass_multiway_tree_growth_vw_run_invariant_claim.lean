-- Prove2me | Theorems.hex_4f.hex_8e.Thm_FoundationsML_MultiClass_multiway_tree_growth_vw_run_invariant_claim
-- name    : FoundationsML.MultiClass.multiway_tree_growth_vw_run_invariant_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:53:21.305571+00:00
-- url     : https://prove2.me/theorems/4f8e6aaf-2c7a-585b-9244-b82ac0e8e293
-- title:
--   VW-tree growth invariant $I(T)\le e(|T|)$ with unrestricted growth, as printed (Mansour–McAllester, Lemma 5.1; false)
-- statement:
--   This records Lemma 5.1 of Mansour and McAllester, *Boosting with Multi-Way Branching in Decision Trees* (NIPS 1999), for the VW-tree growth procedure exactly as printed: the optional growth step may replace a leaf by **any** number of new leaves. **The statement is false.** The corrected version, with at most $v_\ell$ new leaves, is `multiway_tree_growth_vw_run_invariant`.
--
--   Fix $\gamma\in(0,1)$ and let $e(n)=\prod_{i=1}^{n-1}(1-\gamma/i)$. A VW-tree is recorded by the multiset of its leaves $(w_\ell,v_\ell)$, with $I(T)=\sum_\ell e(v_\ell)w_\ell$ and $|T|=\sum_\ell v_\ell$. Starting from one leaf $(w_0,1)$ with $w_0\in[0,1]$, each iteration does two things:
--
--   1. it increments the count of a leaf maximizing $e(v_\ell)w_\ell/v_\ell$;
--   2. it optionally replaces that leaf by new leaves of count $1$ whose weights sum to at most $e(v_\ell)w_\ell$.
--
--   The printed lemma claims $I(T)\le e(|T|)$ throughout.
--
--   The proof in the source asserts that growing leaves keeps $|T|$ unchanged. But $|T|$ grows by $k-v_\ell$ when $k$ leaves replace a leaf of count $v_\ell$. Counterexample: $\gamma=1/2$ and $w_0=1$. Visit the root, so $v=2$ and $I=e(2)=1/2$, then grow three leaves of weight $1/6$. The result has $I=1/2$ but $|T|=3$ and $e(3)=3/8<1/2$.
--
--   **Formalization Note** Runs are reflexive–transitive closures of the one-iteration relation; weights are real.
-- source:
--   Mansour and McAllester, Boosting with Multi-Way Branching in Decision Trees, NIPS 12 (1999), pp. 300-306, https://proceedings.nips.cc/paper_files/paper/1999/file/e1696007be4eefb81b1a1d39ce48681b-Paper.pdf, Section 5, VW tree growth procedure and Lemma 5.1, pp. 304-305

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem multiway_tree_growth_vw_run_invariant_claim (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (w₀ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : w₀ ≤ 1) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    let I : Multiset (ℝ × ℕ) → ℝ := fun T => (T.map fun q => e q.2 * q.1).sum
    let size : Multiset (ℝ × ℕ) → ℕ := fun T => (T.map Prod.snd).sum
    let step : Multiset (ℝ × ℕ) → Multiset (ℝ × ℕ) → Prop := fun T T' =>
      ∃ w v R, T = (w, v) ::ₘ R ∧ (∀ q ∈ T, e q.2 * q.1 / q.2 ≤ e v * w / v) ∧
        (T' = (w, v + 1) ::ₘ R ∨
          ∃ ws : Multiset ℝ, (∀ x ∈ ws, 0 ≤ x) ∧ ws.sum ≤ e (v + 1) * w ∧
            T' = R + ws.map fun x => (x, 1))
    ∀ T, Relation.ReflTransGen step {(w₀, 1)} T → I T ≤ e (size T) := by sorry

end FoundationsML.MultiClass
