-- Prove2me | Theorems.hex_67.hex_95.Thm_FoundationsML_MultiClass_output_code_design_vertex_cover_reduction
-- name    : FoundationsML.MultiClass.output_code_design_vertex_cover_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:21:49.83777+00:00
-- url     : https://prove2.me/theorems/679538e0-dc84-57cd-8be5-24d57678513f
-- title:
--   Designing a discrete output code with few mistakes is NP-hard: the Vertex Cover reduction (Crammer–Singer, Theorem 2)
-- statement:
--   This is the combinatorial core of the NP-completeness proof for designing discrete output codes (Crammer–Singer, Theorem 2): the reduction from Vertex Cover is correct.
--
--   Let $G=(V,E)$ be a graph with vertex set $V=\{v_1,\dots,v_n\}$ and edge set $E$ (no loops). Set $l=2n+1$ and index the coordinates of $\{0,1\}^l$ by two copies $\{1,\dots,n\}$, $\{n+1,\dots,2n\}$ of the vertices and one extra coordinate $l$. Build a sample $\tilde S=\tilde S^E\cup\tilde S^V$ of binary prediction vectors $\bar h\in\{0,1\}^l$:
--
--   1. every edge $\{v_i,v_j\}\in E$ gives two examples of class $1$: one with $h_i=h_j=h_l=1$, and one with $h_{i+n}=h_{j+n}=h_l=1$ (all other coordinates $0$);
--   2. every vertex $v_i$ gives one example of class $2$ with $h_i=h_{i+n}=h_l=1$.
--
--   A code is a matrix $M\in\{0,1\}^{2\times l}$ with rows $\bar M_1,\bar M_2$; an example $\bar h$ of class $1$ is classified correctly iff $\bar M_1\cdot\bar h>\bar M_2\cdot\bar h$, and an example of class $2$ iff $\bar M_2\cdot\bar h>\bar M_1\cdot\bar h$ (ties count as mistakes). Then for every $q\in\mathbb N$,
--
--   $$
--   G \text{ has a vertex cover } U \text{ with } |U|\le q
--   \quad\Longleftrightarrow\quad
--   \exists\, M\in\{0,1\}^{2\times l} \text{ making at most } q \text{ mistakes on } \tilde S .
--   $$
--
--   Since $\tilde S$ is computable in polynomial time from $G$, this shows that deciding whether some discrete code achieves at most $q$ training mistakes is NP-hard already for $k=2$ classes with linear confidence $K(\bar u,\bar v)=\bar u\cdot\bar v$.
--
--   **Formalization Note** Vertices are `Fin n`; the coordinates are `Fin n ⊕ Fin n ⊕ Unit` (first copy, second copy, extra coordinate). Edges are a `Finset` of ordered pairs with distinct endpoints (both orientations may occur). An example is represented by its support set, and $\bar M_r\cdot\bar h$ is the number of support coordinates where row $r$ equals $1$. Rows are indexed $0,1$ instead of $1,2$.
-- source:
--   Crammer and Singer, On the Learnability and Design of Output Codes for Multiclass Problems, COLT 2000, https://www.learningtheory.org/colt2000/papers/CrammerSinger.pdf, Section 4, p. 38, Theorem 2 and its proof (reduction from Vertex Cover, Eqs. (7)-(8))

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem output_code_design_vertex_cover_reduction {n : ℕ} (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 ≠ p.2) (q : ℕ) :
    let x : Fin n ⊕ Fin n ⊕ Unit := Sum.inr (Sum.inr ())
    let score : (Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool) → Fin 2 →
        Finset (Fin n ⊕ Fin n ⊕ Unit) → ℕ :=
      fun M r S => ∑ t ∈ S, (M r t).toNat
    let E1 : Fin n × Fin n → Finset (Fin n ⊕ Fin n ⊕ Unit) := fun p => {Sum.inl p.1, Sum.inl p.2, x}
    let E2 : Fin n × Fin n → Finset (Fin n ⊕ Fin n ⊕ Unit) :=
      fun p => {Sum.inr (Sum.inl p.1), Sum.inr (Sum.inl p.2), x}
    let N : Fin n → Finset (Fin n ⊕ Fin n ⊕ Unit) := fun v => {Sum.inl v, Sum.inr (Sum.inl v), x}
    -- an example of class 1 is correct iff row 0 scores strictly higher; class 2 symmetrically
    let mis1 : (Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool) → Finset (Fin n ⊕ Fin n ⊕ Unit) → ℕ :=
      fun M S => if score M 1 S < score M 0 S then 0 else 1
    let mis2 : (Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool) → Finset (Fin n ⊕ Fin n ⊕ Unit) → ℕ :=
      fun M S => if score M 0 S < score M 1 S then 0 else 1
    let mistakes : (Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool) → ℕ := fun M =>
      ∑ p ∈ E, (mis1 M (E1 p) + mis1 M (E2 p)) + ∑ v, mis2 M (N v)
    (∃ U : Finset (Fin n), (∀ p ∈ E, p.1 ∈ U ∨ p.2 ∈ U) ∧ U.card ≤ q) ↔
      (∃ M : Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool, mistakes M ≤ q) := by sorry

end FoundationsML.MultiClass
