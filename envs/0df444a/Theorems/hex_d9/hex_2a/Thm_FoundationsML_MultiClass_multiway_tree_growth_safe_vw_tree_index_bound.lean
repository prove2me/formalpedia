-- Prove2me | Theorems.hex_d9.hex_2a.Thm_FoundationsML_MultiClass_multiway_tree_growth_safe_vw_tree_index_bound
-- name    : FoundationsML.MultiClass.multiway_tree_growth_safe_vw_tree_index_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:05:55.876136+00:00
-- url     : https://prove2.me/theorems/d92a6ab0-01fe-59f1-846d-ea06125c3d7d
-- title:
--   Locally well-formed, globally safe VW-trees satisfy $I(T)\le e(|T|)$ (Mansour–McAllester, Lemma 5.2)
-- statement:
--   This is Lemma 5.2 of Mansour and McAllester, *Boosting with Multi-Way Branching in Decision Trees* (NIPS 1999).
--
--   Fix $\gamma\in(0,1)$ and let $e(n)=\prod_{i=1}^{n-1}(1-\gamma/i)$. Consider a finite rooted tree with node weights $w_x\ge0$ and root weight $w_{\mathrm{root}}\le1$. Write $C(m)$ for the set of children of $m$. Turn it into a VW-tree by giving every internal node $m$ visitation count $v_m=|C(m)|$ and every leaf count $1$; then
--   $$
--   I(T)=\sum_{\ell\ \text{leaf}}w_\ell,\qquad |T|=\#\{\text{leaves}\}.
--   $$
--   The tree is **locally well-formed** if every internal node $m$ has $|C(m)|\ge2$ and
--   $$
--   \sum_{c\in C(m)}w_c\le e(|C(m)|)\,w_m .
--   $$
--   It is **globally safe** if, for every leaf $\ell$ and every internal node $m$,
--   $$
--   w_\ell\le\frac{e(|C(m)|-1)\,w_m}{|C(m)|-1}.
--   $$
--
--   **Lemma.** A locally well-formed and globally safe VW-tree satisfies
--   $$
--   I(T)\le e(|T|).
--   $$
--
--   As the source explains, such a tree is a possible output of the VW growth procedure, so the bound follows from Lemma 5.1 (`multiway_tree_growth_vw_run_invariant`). With Lemma 5.3 (local well-formedness of $\mathrm{VW}(T)$) and Lemma 5.4 (global safety; see `multiway_tree_growth_global_safety_bound` and `multiway_tree_growth_leaf_internal_weight_invariant`), it proves the paper's main theorem: $\gamma$-boosting runs of the multi-branch procedure achieve $I(T)\le e(|T|)\le|T|^{-\gamma}$.
--
--   **Formalization Note** The tree has nodes `Fin n` with root `0` and a parent map satisfying `parent c < c`; the children of $m$ are the non-root nodes with parent $m$. The condition $|C(m)|\ge2$ holds for decision-tree branchings and is needed because the VW procedure grows a node only after visiting it, at count at least $2$.
-- source:
--   Mansour and McAllester, Boosting with Multi-Way Branching in Decision Trees, NIPS 12 (1999), pp. 300-306, https://proceedings.nips.cc/paper_files/paper/1999/file/e1696007be4eefb81b1a1d39ce48681b-Paper.pdf, Section 5, definitions of locally-well-formed and globally-safe VW-trees and Lemma 5.2 with proof, p. 305

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem multiway_tree_growth_safe_vw_tree_index_bound (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (hn : 0 < n)
    (parent : Fin n → Fin n) (hpar : ∀ c : Fin n, c ≠ ⟨0, hn⟩ → parent c < c)
    (w : Fin n → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : w ⟨0, hn⟩ ≤ 1) :
    let e : ℕ → ℝ := fun j => ∏ i ∈ range (j - 1), (1 - γ / (i + 1))
    -- the children of a node; node `⟨0, hn⟩` is the root
    let kids : Fin n → Finset (Fin n) := fun m => univ.filter fun c => c ≠ ⟨0, hn⟩ ∧ parent c = m
    -- locally well-formed: an internal node `m` (visitation count `|C(m)| ≥ 2`) has children
    -- of total weight at most `e(|C(m)|) w_m`
    (∀ m, (kids m).Nonempty → 2 ≤ (kids m).card ∧ ∑ c ∈ kids m, w c ≤ e (kids m).card * w m) →
    -- globally safe: `e(1) w_l / 1 ≤ e(v_m - 1) w_m / (v_m - 1)` for every leaf `l` and internal `m`
    (∀ l m, kids l = ∅ → (kids m).Nonempty →
      w l ≤ e ((kids m).card - 1) * w m / (((kids m).card - 1 : ℕ) : ℝ)) →
    -- `I(T) ≤ e(|T|)`, where leaves have visitation count 1
    ∑ l ∈ univ.filter (fun l => kids l = ∅), w l ≤ e (univ.filter fun l => kids l = ∅).card := by sorry

end FoundationsML.MultiClass
