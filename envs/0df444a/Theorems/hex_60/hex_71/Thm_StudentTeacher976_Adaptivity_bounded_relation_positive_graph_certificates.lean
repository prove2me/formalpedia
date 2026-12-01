-- Prove2me | Theorems.hex_60.hex_71.Thm_StudentTeacher976_Adaptivity_bounded_relation_positive_graph_certificates
-- name    : StudentTeacher976.Adaptivity.bounded_relation_positive_graph_certificates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:34:48.087238+00:00
-- url     : https://prove2.me/theorems/6071cc71-44a6-5403-b7db-a6d4dbf40e9f
-- title:
--   Bounded relation graphs admit original-input positive certificate bounds
-- statement:
--   Let $i\ge0$ and let $R$ be any binary-word relation. Suppose a polynomial $b$ bounds the length of every permitted answer, and its canonical pair graph belongs to the next existential level:
--
--   $$R(x,y)\Longrightarrow |y|\le b(|x|),\qquad G_R=\{\langle x,y\rangle:R(x,y)\}\in\Sigma_{i+1}^p.$$
--
--   There are one polynomial $c$ and one predicate $V$ whose canonical triple language lies in $\Delta_{i+1}^p$, such that
--
--   $$R(x,y)\Longleftrightarrow\exists z\in\{0,1\}^{c(|x|)}\ V(x,y,z).$$
--
--   The certificate bound depends on the original input length, even though the given graph verifier measures its certificate bound in the length of the encoded pair. The bound $b$ and the graph verifier are fixed before inputs. No totality or refutable-presentation hypothesis is needed. Candidates exceeding the answer bound are rejected; malformed triple encodings are rejected by the verifier's canonical-encoding check. Empty inputs and zero certificate widths are included.
--
--   This isolates the length normalization used for positive validity certificates in certified Student–Teacher presentations. The positive graph hypothesis remains explicit; the conclusion does not construct a positive verifier from a merely refutable presentation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6, polynomial answer bounds and original-input certificate lengths. Derived normalization interface, using only the answer-bound clause, not totality or refutability. Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, Section5.2 Definition5.4 printedp93/PDFp5, bounded existential witness normal form.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.bounded_relation_positive_graph_certificates (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (hbound : ∀ x y,R x y → y.length≤b.eval x.length)
    (hgraph : ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)∈StudentTeacher976.Adaptivity.Sigma (i+1)) :
    ∃ (c : Polynomial ℕ) (V : Word → Word → Word → Prop),
      {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      ∀ x y,R x y ↔ ∃ z,z.length=c.eval x.length ∧ V x y z := by sorry
