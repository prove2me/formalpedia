-- Prove2me | Theorems.hex_ab.hex_87.Thm_StudentTeacher976_Adaptivity_refutable_presentation_iff_sigma_graph_complement
-- name    : StudentTeacher976.Adaptivity.refutable_presentation_iff_sigma_graph_complement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:40:47.01216+00:00
-- url     : https://prove2.me/theorems/ab8701ad-2c6f-5783-9857-91fce1f4d5f6
-- title:
--   Refutable presentations characterize total bounded next-level co-Sigma relations
-- statement:
--   Let $i\ge0$ and let $R$ be a total binary-word search relation with one polynomial bound $b$ on every permitted answer. Let $G_R$ be its canonically encoded pair graph. Then
--
--   $$R\text{ admits a faithful level-}i\text{ refutable presentation}\quad\Longleftrightarrow\quad G_R^{\mathrm c}\in\Sigma_{i+1}^p.$$
--
--   A refutable presentation consists of an efficient predicate in $\Delta_{i+1}^p$ and one polynomial specifying exact refutation width in the original input length, with bounded universal acceptance equivalent to $R$. The complement is taken in the whole word space, including malformed pair encodings.
--
--   For the converse, totality supplies one fixed valid pair used as a rejection marker. The bounded subrelation of nonmembers need not be total. Its positive certificates can nevertheless be normalized to depend only on the original input length, then negated inside the refutation test. Oversized answers are rejected directly. All programs, constants, bounds and predicates are fixed before inputs; empty inputs and zero certificate widths are included.
--
--   This gives the graph-language characterization of Definition1.1 while retaining its original-input convention. It characterizes existence of a presentation, without transferring any student's strategy or reducing a game's round budget.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission#976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6, total polynomially bounded relations specified by a Delta_i bounded universal test. Equivalent graph-language characterization with exact certificate padding. Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, Definition5.4 printedp93/PDFp5 and Theorem5.15 printedpp98–99/PDFpp10–11, bounded existential and oracle normal forms.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.refutable_presentation_iff_sigma_graph_complement (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y) (hbound : ∀ x y,R x y → y.length≤b.eval x.length) :
    Nonempty (RefutablePresentation i R) ↔
      ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
