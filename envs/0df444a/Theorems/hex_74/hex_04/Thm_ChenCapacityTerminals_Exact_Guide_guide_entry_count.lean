-- Prove2me | Theorems.hex_74.hex_04.Thm_ChenCapacityTerminals_Exact_Guide_guide_entry_count
-- name    : ChenCapacityTerminals.Exact.Guide.guide_entry_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:33:22.160534+00:00
-- url     : https://prove2.me/theorems/74046fba-c04b-4aed-9f2a-7c70e033e856
-- title:
--   Lemma 2.3: disjoint $\tau$-heavy charges give $\le (1+K)f(X)/\tau$ guide entries
-- statement:
--   This is the final counting step of Lemma 2.3 (charging entries of a guide tree): at most $(1+K)\,f(X)/\tau$ guide edges enter $X$, where $K=\min\{R,\lfloor\log_2 n\rfloor\}$.
--
--   Let the arcs entering $X$ have nonnegative capacities, with total $f(X)$, and let $\tau>0$. The guide edges entering $X$ split into two kinds.
--
--   1. **Whole targets.** Each such entry $i$ is charged a set $S_i$ of entering arcs of weight greater than $\tau$, and these charges are pairwise disjoint.
--   2. **Mixed targets.** Each such entry $i$ is assigned a class $\kappa(i)<K$ (its rank or round) and a bundle $T_i$ of entering arcs of weight greater than $\tau$. Bundles in the same class are pairwise disjoint; bundles in different classes may share arcs.
--
--   Then the number of entries is bounded:
--   $$\#\{\text{entries}\}\le(1+K)\,\frac{f(X)}{\tau}.$$
--
--   In the paper: "at most $f(X)/\tau$ entries have a whole target", "each class charges at most $f(X)$ since its bundles are internal to disjoint parts", and "an original arc may recur in different classes and in the whole-target count. Adding the two bounds pays for exactly this possibility."
--
--   **Formalization Note.** The capacities are abstracted as a finite arc set of total weight $f(X)$. Charges and bundles are subsets of it.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, proof of Lemma 2.3 ('Thus at most f(X)/τ entries have a whole target'; 'each class charges at most f(X) ... There are at most min{R, ⌊log2 n⌋} classes ... Adding the two bounds pays for exactly this possibility').

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

open Finset in
theorem guide_entry_count {ι E : Type} [DecidableEq ι] [DecidableEq E] (arcs : Finset E) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (τ : ℝ) (hτ0 : 0 < τ)
    (whole : Finset ι) (S : ι → Finset E) (hS : ∀ i ∈ whole, S i ⊆ arcs)
    (hSd : ∀ i ∈ whole, ∀ j ∈ whole, i ≠ j → Disjoint (S i) (S j))
    (hSτ : ∀ i ∈ whole, τ < (S i).sum c)
    (mixed : Finset ι) (K : ℕ) (cls : ι → ℕ) (hcls : ∀ i ∈ mixed, cls i < K)
    (T : ι → Finset E) (hT : ∀ i ∈ mixed, T i ⊆ arcs)
    (hTd : ∀ i ∈ mixed, ∀ j ∈ mixed, i ≠ j → cls i = cls j → Disjoint (T i) (T j))
    (hTτ : ∀ i ∈ mixed, τ < (T i).sum c) :
    ((whole ∪ mixed).card : ℝ) ≤ (1 + K) * arcs.sum c / τ := by sorry

end ChenCapacityTerminals.Exact.Guide
