-- Prove2me | Theorems.hex_6a.hex_08.Thm_StudentTeacher976_Adaptivity_positive_graph_certificates
-- name    : StudentTeacher976.Adaptivity.positive_graph_certificates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:34:34.490646+00:00
-- url     : https://prove2.me/theorems/6a08aa1d-6da8-4462-8046-3fe17014d91b
-- title:
--   Positive graph certificates with a bound in the original input length
-- statement:
--   Let $i\ge0$ and let $R$ be a total, polynomially bounded relation on binary words, with a faithful level-$i$ refutable presentation $P$. Suppose its canonically encoded graph belongs to the next Sigma level:
--
--   $$
--   G_R=\{\langle x,y\rangle:R(x,y)\}\in\Sigma_{i+1}^p.
--   $$
--
--   There are one polynomial $c$ and one predicate $V\in\Delta_{i+1}^p$ such that, for every input $x$ and candidate $y$,
--
--   $$
--   R(x,y)\quad\Longleftrightarrow\quad
--   \exists z\in\{0,1\}^{c(|x|)}\ V(x,y,z).
--   $$
--
--   The polynomial depends on the fixed presentation and graph verifier, and is chosen before all inputs and candidates. It bounds certificate length in the original input length, even though graph membership is initially a language problem on encoded pairs. All empty-input and zero-width cases are included.
--
--   This normalization supplies the exact certificate interface used in certified Student–Teacher presentations. The graph-membership hypothesis is explicit: a merely refutable presentation does not supply it. The result does not assume a winning student, decision hardness, or closure of the hierarchy under complement.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976, October2026, Definition1.1 p.6 (polynomial answer bound and input-length certificate convention), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Derived normalization interface, not a separately numbered assertion in the source. The additional graph-in-Sigma hypothesis uses the bounded-existential normal form of Arora–Barak, Computational Complexity: A Modern Approach, Chapter5 Definition5.4, printedp.93/PDFp.5, https://theory.cs.princeton.edu/complexity/phchap.pdf.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.positive_graph_certificates (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (hgraph : ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)∈StudentTeacher976.Adaptivity.Sigma (i+1)) :
    ∃ (c : Polynomial ℕ) (V : Word → Word → Word → Prop),
      {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      ∀ x y,R x y ↔ ∃ z,z.length=c.eval x.length ∧ V x y z := by sorry
