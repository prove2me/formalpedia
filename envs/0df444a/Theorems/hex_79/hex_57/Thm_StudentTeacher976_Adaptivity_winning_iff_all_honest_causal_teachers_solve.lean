-- Prove2me | Theorems.hex_79.hex_57.Thm_StudentTeacher976_Adaptivity_winning_iff_all_honest_causal_teachers_solve
-- name    : StudentTeacher976.Adaptivity.winning_iff_all_honest_causal_teachers_solve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:33:12.687869+00:00
-- url     : https://prove2.me/theorems/79572a8a-de15-52bd-91d9-8725251b7db7
-- title:
--   Winning histories are exactly success against every honest causal teacher
-- statement:
--   Let $R$ have a faithful refutable presentation $P$ at hierarchy level $i$, and let $f$ be a causal student with round and query functions $r,q$. Put $n_*=\max\{1,|x|\}$. A teacher $\theta(x,t,H)$ returns the current batch using only the input, the round and the preceding reply history. It is legal if every returned batch has exactly $q(n_*)$ replies of the exact width prescribed by $P$.
--
--   Call this teacher pointwise honest if, at every input, round, preceding history and query index, a passing test implies an actual answer:
--
--   $$P\bigl(x,f(x,t,H)_j,\theta(x,t,H)_j\bigr)\ \Longrightarrow\ R\bigl(x,f(x,t,H)_j\bigr),\qquad j<q(n_*).$$
--
--   Let its actual reply history be defined by
--
--   $$H_\theta(x,0)=\varnothing,\qquad H_\theta(x,t+1)=H_\theta(x,t)\mathbin{\frown}[\theta(x,t,H_\theta(x,t))].$$
--
--   Then the universal complete-history winning condition is equivalent to success against every legal pointwise honest causal teacher:
--
--   $$\operatorname{StudentWins}_P(r,q,f)\quad\Longleftrightarrow\quad
--   \forall\theta\text{ legal and pointwise honest}\ \forall x\ \exists t<r(n_*)\ \exists j<q(n_*)\ R\bigl(x,f(x,t,H_\theta(x,t))_j\bigr).$$
--
--   The quantification includes arbitrary teachers, without any computation or advice bound. Honesty and legality are global conditions on every preceding history, not only the teacher's actual run. No uniformity, polynomial-time resource or student-shape hypothesis is needed for this semantic equivalence; query indices use the published default-indexing convention. It also covers zero round or query budgets.
--
--   This equivalence connects the complete-history semantics of the game with unrestricted operational counterexample teachers. It does not construct an efficient teacher or translate refutations between different presentations.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (all refutation histories, causal simultaneous-query rounds and unrestricted teachers), §3.1 p20 (fixing a counterexample teacher and following its actual preceding replies). Derived equivalence between complete-history winning and all globally legal pointwise honest causal teacher runs; no computational restriction on the teacher.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.winning_iff_all_honest_causal_teachers_solve {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) :
    StudentWins P r q f ↔
      ∀ teacher : Word→ℕ→List (List Word)→List Word,
        (∀ x t H,(teacher x t H).length=resource q x.length ∧
          ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length) →
        (∀ x t H j,j<resource q x.length →
          P.test x ((f x t H).getD j []) ((teacher x t H).getD j []) →
          R x ((f x t H).getD j [])) →
        ∀ x,
          let H : ℕ→List (List Word) := Nat.rec []
            (fun t past => past ++ [teacher x t past])
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            R x ((f x t (H t)).getD j []) := by sorry
