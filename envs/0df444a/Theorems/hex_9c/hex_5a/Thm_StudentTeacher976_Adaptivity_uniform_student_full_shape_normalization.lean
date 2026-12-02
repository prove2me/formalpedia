-- Prove2me | Theorems.hex_9c.hex_5a.Thm_StudentTeacher976_Adaptivity_uniform_student_full_shape_normalization
-- name    : StudentTeacher976.Adaptivity.uniform_student_full_shape_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:06:01.645738+00:00
-- url     : https://prove2.me/theorems/9c5ace49-a485-57fc-98f3-2ce43cc7427a
-- title:
--   Uniform students admit full shape normalization at the same oracle level
-- statement:
--   Fix a hierarchy level $i$, a faithful level-$i$ refutable presentation $P$ of a relation $R$, polynomial-time unary round and query functions $r,q$, and a uniform $\mathrm{FP}^{\Sigma_i^p}$ student $f$. No shape or winning hypothesis on $f$ is assumed.
--
--   There is a uniform $\mathrm{FP}^{\Sigma_i^p}$ student $g$ with the full prescribed student shape: before the round budget, every legal prefix yields exactly the prescribed number of candidates, with one polynomial bounding every candidate length; at and after the budget, the output batch is empty for every history. For every history and permitted round and coordinate,
--
--   $$t<r(\max\{1,|x|\}),\quad j<q(\max\{1,|x|\})
--   \quad\Longrightarrow\quad g(x,t,H)_j=f(x,t,H)_j.$$
--
--   Indices use the published empty-word default. Consequently,
--
--   $$\operatorname{StudentWins}(P,r,q,g)
--   \quad\Longleftrightarrow\quad
--   \operatorname{StudentWins}(P,r,q,f).$$
--
--   The realizer is one uniform oracle program with one global polynomial clock on all serialized inputs. No advice or stronger oracle is introduced. The relation, presentation and refutation strings remain the same. Empty inputs use the existing length-one convention, and zero resource values are allowed.
--
--   This justifies effective normalization of the uniform students in Definition 1.2 while preserving their round and query budgets. It does not convert one refutation presentation into another.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2, p.7: uniform polynomial-time oracle students, fixed parallel query counts and rejection after the round budget. Derived operational shape normalization, retaining the original predicate and resource functions.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_student_full_shape_normalization (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : UniformStudent i f) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P r q g ∧
      (∀ x t H j,t<resource r x.length → j<resource q x.length →
        (g x t H).getD j []=(f x t H).getD j []) ∧
      (StudentWins P r q g ↔ StudentWins P r q f) := by sorry
