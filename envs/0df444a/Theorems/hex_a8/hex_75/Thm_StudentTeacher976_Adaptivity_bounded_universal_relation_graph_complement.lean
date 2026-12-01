-- Prove2me | Theorems.hex_a8.hex_75.Thm_StudentTeacher976_Adaptivity_bounded_universal_relation_graph_complement
-- name    : StudentTeacher976.Adaptivity.bounded_universal_relation_graph_complement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:27:57.080065+00:00
-- url     : https://prove2.me/theorems/a8751d5c-c638-53c7-8f0f-e30907eb0889
-- title:
--   Bounded universal relation graphs have next-level existential complements
-- statement:
--   Let $i\ge0$ and let $R$ be any binary-word relation. Suppose an efficient oracle test $\varphi$, with its canonically encoded triple language in $\Delta_{i+1}^p$, and a polynomial $b$ with nonnegative integer coefficients satisfy
--
--   $$R(x,y)\ \Longleftrightarrow\ \forall z\in\{0,1\}^{b(|x|)}\ \varphi(x,y,z).$$
--
--   For the canonical pair graph $G_R$, one has
--
--   $$G_R^{\mathrm c}\in\Sigma_{i+1}^p,\qquad G_R=\{\langle x,y\rangle:R(x,y)\}.$$
--
--   This consequence of bounded universal verification needs neither totality of $R$ nor a polynomial bound on valid answers. The complement includes every malformed pair encoding. On valid pairs, a refutation is padded to a polynomial in the whole encoded pair length and cropped back to the prescribed width determined by the first component.
--
--   This isolates the hierarchy normal form underlying the refutable-search definition from its additional search-specific totality and boundedness conditions. All machines and polynomials are fixed before inputs; empty words and zero refutation widths are included.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6, bounded universal verifier clause. Derived graph-complement normal form; the argument does not use that definitions separate totality or answer-bound clauses. Standard hierarchy closure: Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, Definition5.4 printedp93/PDFp5 and Theorem5.15 printedpp98–99/PDFpp10–11.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.bounded_universal_relation_graph_complement (i : ℕ) (R : SearchRelation) (test : Word → Word → Word → Prop)
    (p : Polynomial ℕ)
    (heff : {s | ∃ x y z,s=tup [x,y,z] ∧ test x y z}∈Delta i)
    (hrep : ∀ x y,R x y ↔ ∀ z,z.length=p.eval x.length → test x y z) :
    ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
