-- Prove2me | Theorems.hex_d4.hex_63.Thm_StudentTeacher976_Adaptivity_uniform_simulation_selects_on_every_locally_winning_input
-- name    : StudentTeacher976.Adaptivity.uniform_simulation_selects_on_every_locally_winning_input
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:19:58.035396+00:00
-- url     : https://prove2.me/theorems/d463e6f0-1b32-5d5d-8c41-8c004985ed03
-- title:
--   One next-level uniform selector works on every locally winning input
-- statement:
--   Fix a hierarchy level $i$, a faithful level-$i$ refutable presentation $P$ of $R$, polynomial-time unary round and query functions $r,q$, and ANY uniform level-$i$ student $f$. No shape or winning hypothesis on $f$ is assumed.
--
--   Call an input locally winning for this student when every complete legal reply history contains a passing candidate at a permitted round and coordinate. There exists ONE uniform selector at the next oracle level such that
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_{i+1}^p}\quad\forall x\quad
--   \bigl[x\text{ is locally winning for }(P,r,q,f)\bigr]\ \Longrightarrow\ R(x,S(x)).$$
--
--   The same program, oracle and global polynomial clock serve all inputs, including inputs where the student does not win. There is no algorithm or additional assumption for recognizing the set of locally winning inputs, and no advice. In particular, this is one selector for the entire set, rather than a separately chosen program for each input.
--
--   Candidate indexing uses the existing empty-word default. Empty raw inputs use the length-one resource convention, and zero resource values are permitted. The original relation, predicate and certificate widths are retained.
--
--   This sharpens the simulation upper bound for globally winning games by identifying the full input domain on which its uniform next-level program is correct. It retains the additional oracle level needed to compute honest refutations.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2 p.7 and §3.1 pp.20–21, Algorithm 1: simulation correctness on tested inputs. Derived uniform operational upper bound using an actual honest next-level teacher and same-level student normalization. The additional oracle level is explicit and is not available to the source lower-bound simulation without a further argument.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_simulation_selects_on_every_locally_winning_input (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : UniformStudent i f) :
    ∃ S : Word→Word,InFP (i+1) S ∧ ∀ x,
      (∀ K,HistoryShape (resource r x.length) (resource q x.length)
        (P.refutationLength.eval x.length) K →
        ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
          P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j [])) → R x (S x) := by sorry
