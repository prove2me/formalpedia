-- Prove2me | Theorems.hex_74.hex_14.Thm_StudentTeacher976_Adaptivity_exact_positive_certificates_imply_sigma_graph
-- name    : StudentTeacher976.Adaptivity.exact_positive_certificates_imply_sigma_graph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T08:14:21.641697+00:00
-- url     : https://prove2.me/theorems/74147355-3101-5cea-aaba-b44b6639e0f1
-- title:
--   Exact positive certificates place the relation graph in the next Sigma level
-- statement:
--   Let $R$ be any binary-word relation, let $c$ be a polynomial with nonnegative integer coefficients, and let $V(x,y,z)$ be a predicate decidable by one polynomial-time machine with a fixed $\Sigma_i^p$ oracle. Suppose
--
--   $$R(x,y)\quad\Longleftrightarrow\quad
--   \exists z\in\{0,1\}^{c(|x|)}\ V(x,y,z).$$
--
--   Then the canonically encoded relation graph satisfies
--
--   $$G_R=\{\langle x,y\rangle:R(x,y)\}\in\Sigma_{i+1}^p.$$
--
--   No totality or bound on the length of $y$ is required. Malformed pair encodings are outside $G_R$, and zero-length certificates and the empty input are included. The verifier rejects malformed outer pairs, pads certificate length from $c(|x|)$ to $c(|\langle x,y\rangle|)$, and reads the prescribed prefix.
--
--   This is the positive-certificate counterpart of the refutation normal form in Definition1.1 and the witness presentations used in §3.1. It gives a language-class interface for exact input-length certificate presentations without asserting an original-level decision algorithm.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 and §3.1 p19 (exact-width oracle-verifiable witness predicates and relation graphs); derived bounded existential graph closure. Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.2 Definition5.4 printedp93/PDFp5: existential-first hierarchy presentations, with polynomial padding of the first existential block.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.exact_positive_certificates_imply_sigma_graph {i : ℕ} (R : SearchRelation) (c : Polynomial ℕ)
    (V : Word→Word→Word→Prop)
    (heff : {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i)
    (hrep : ∀ x y,R x y ↔ ∃ v : Word,v.length=c.eval x.length ∧ V x y v) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
