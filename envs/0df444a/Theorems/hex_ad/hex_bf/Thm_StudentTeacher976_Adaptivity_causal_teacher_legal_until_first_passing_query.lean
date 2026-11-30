-- Prove2me | Theorems.hex_ad.hex_bf.Thm_StudentTeacher976_Adaptivity_causal_teacher_legal_until_first_passing_query
-- name    : StudentTeacher976.Adaptivity.causal_teacher_legal_until_first_passing_query
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:11:52.315076+00:00
-- url     : https://prove2.me/theorems/adbf0b7d-4e9c-5ae0-90da-bb77c652f076
-- title:
--   A winning causal run needs legal replies only until its first passing query
-- statement:
--   Let $P$ be a refutable presentation and let a student have the prescribed candidate shape and win against every complete legal reply history, with round and query functions $r$ and $q$. Fix an input $x$ and any causal teacher. Its actual history is obtained by appending each batch of replies to the preceding history.
--
--   Assume the teacher returns one exact-width reply per actual candidate at round $t$ whenever every query at every preceding round failed its corresponding test. Then this actual run has a first passing round within the budget:
--
--   $$\exists t<r(|x|)\;\exists j<q(|x|):\qquad \varphi(x,y_{t,j},z_{t,j}),$$
--
--   and every corresponding test at every earlier round is false. The selected index also lies within the actual current candidate batch. Empty-input budgets use the formal resource convention $r(1)$ and $q(1)$.
--
--   No legality condition is imposed after the first passing round. No efficiency or honesty assumption is made on the teacher: the conclusion asserts passage of the presentation test, rather than validity of the same candidate as an answer for the underlying relation. This isolates the terminal-run reasoning used when simulations stop at their first successful test.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 universally winning students; Section3.1 p20 treatment of runs which have already won. Derived causal-prefix lemma retaining the exact round and query budgets and imposing reply legality only before success.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.causal_teacher_legal_until_first_passing_query {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<resource q x.length → j<(f x s (H s)).length →
        ¬P.test x ((f x s (H s)).getD j []) ((teacher x s (H s) (f x s (H s))).getD j [])) →
      (teacher x t (H t) (f x t (H t))).length=(f x t (H t)).length ∧
      ∀ z∈teacher x t (H t) (f x t (H t)),z.length=P.refutationLength.eval x.length) →
    ∃ t,t<resource r x.length ∧
      (∀ s,s<t → ∀ j,j<resource q x.length → j<(f x s (H s)).length →
        ¬P.test x ((f x s (H s)).getD j []) ((teacher x s (H s) (f x s (H s))).getD j [])) ∧
      ∃ j,j<resource q x.length ∧ j<(f x t (H t)).length ∧
        P.test x ((f x t (H t)).getD j []) ((teacher x t (H t) (f x t (H t))).getD j []) := by sorry
