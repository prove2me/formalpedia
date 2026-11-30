-- Prove2me | Theorems.hex_a9.hex_c7.Thm_StudentTeacher976_Adaptivity_next_level_honest_teacher
-- name    : StudentTeacher976.Adaptivity.next_level_honest_teacher
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:31:11.500482+00:00
-- url     : https://prove2.me/theorems/a9c768dd-046e-502a-b649-f25faaacbb6f
-- title:
--   Every refutable presentation has an honest teacher one oracle level higher
-- statement:
--   Let $i\ge0$, let $R(x,y)$ be a total polynomially bounded binary-word search relation, and fix a faithful refutable presentation $P$ with deterministic $\Sigma_i^p$-oracle test $\varphi_P$ and refutation polynomial $b_P$. There is a teacher $\tau$ realized by a single uniform program in the next oracle class,
--
--   $$
--   \mathrm{FP}^{\Sigma_{i+1}^p},
--   $$
--
--   whose input is the self-delimiting encoding of an input word $x$ and a finite batch $C$ of candidate answers. For every such input and batch,
--
--   $$
--   |\tau(x,C)|=|C|,\qquad
--   \forall z\in\tau(x,C):\ |z|=b_P(|x|),
--   $$
--
--   and
--
--   $$
--   \bigl(\exists j<|C|:\ \varphi_P(x,C_j,\tau(x,C)_j)\bigr)
--   \quad\Longrightarrow\quad
--   \exists y\in C:\ R(x,y).
--   $$
--
--   Thus every batch containing only invalid candidates is fully refuted. The machine, its oracle and its polynomial clock are fixed for the entire input domain. It halts on malformed encodings as well; the realization and honesty specifications are imposed on the displayed canonical encodings. Empty batches, empty inputs, and zero refutation width are included.
--
--   This constructs a computational teacher with one additional oracle level and no advice. It does not construct a teacher in the original student class, and it has no winning-student hypothesis. It separates refutation search from the subsequent bounded game simulation.
--
--   **Formalization Note.** This is a derived interface for Definitions1.1–1.2 of the pinned submission, implemented through bounded witness search, rather than a separately numbered claim in that submission.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), Definitions1.1–1.2 pp.6–7 and §3.1 pp.19–21 (the operational role of actual counterexamples), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Derived higher-oracle implementation by bounded search-to-decision: Barak, Introduction to Theoretical Computer Science, §16.1 Theorem16.1 and Algorithm16.2, printedpp.503–505/PDFpp.3–5, https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.next_level_honest_teacher (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R) :
    ∃ (teacher : Word → List Word → List Word) (T : Word → Word),
      InFP (i+1) T ∧ (∀ x C,T (tup [x,tup C])=tup (teacher x C)) ∧
      (∀ x C,(teacher x C).length=C.length ∧
        ∀ z∈teacher x C,z.length=P.refutationLength.eval x.length) ∧
      (∀ x C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x C).getD j [])) →
        ∃ y∈C,R x y) := by sorry
