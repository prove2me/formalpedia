-- Prove2me | Theorems.hex_b4.hex_74.Thm_StudentTeacher976_Adaptivity_advised_student_exact_query_arity_normalization
-- name    : StudentTeacher976.Adaptivity.advised_student_exact_query_arity_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T14:43:37.534163+00:00
-- url     : https://prove2.me/theorems/b4745c25-f233-510a-bacf-ec03136fc09d
-- title:
--   Advised students can output exactly the prescribed number of queries
-- statement:
--   Fix $i\ge0$, a polynomial-time unary query function $q$, and a student $f$ with one original-level advised realizer on serialized calls. There exists a student $g$ with an advised realizer at the SAME oracle level such that, for every input, round and preceding history,
--
--   $$|g(x,t,H)|=q(\max\{1,|x|\}).$$
--
--   At every permitted query coordinate the indexed candidate is unchanged:
--
--   $$j<q(\max\{1,|x|\})\quad\Longrightarrow\quad
--    g(x,t,H)_j=f(x,t,H)_j,$$
--
--   where out-of-range indexing on the original batch uses the empty word. Consequently, for every underlying relation $R$, every faithful level-$i$ refutable presentation $P$ of $R$, and every round function $r$,
--
--   $$\operatorname{StudentWins}(P,r,q,g)
--   \quad\Longleftrightarrow\quad
--   \operatorname{StudentWins}(P,r,q,f).$$
--
--   The construction truncates surplus candidates and pads missing ones with the existing empty-word indexing default. It uses one globally clocked advised program, with advice shared by serialized input length, and adds no oracle level. No positivity or monotonicity assumption on $q$ is needed. The empty input uses $q(1)$, as in the existing resource convention.
--
--   This normalizes only the number of queries. It does not assert a full student-shape condition or rejection after an arbitrary round budget, and it changes neither the presentation nor the refutation strings.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 exactly q simultaneous candidates, polynomial-time query functions and causal histories. Derived structural padding/truncation normalization for the published indexed winning condition and its advised-realizer extension. The existing formalization uses the empty word for out-of-range candidate indexing and length-one resources on empty raw inputs. No refutation-presentation translation is involved.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_student_exact_query_arity_normalization (i : ℕ) (q : ℕ→ℕ) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H)) :
    ∃ g : Student,
      (∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
        G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H)) ∧
      (∀ x t H,(g x t H).length=resource q x.length) ∧
      (∀ x t H j,j<resource q x.length → (g x t H).getD j []=(f x t H).getD j []) ∧
      (∀ (R : SearchRelation) (P : RefutablePresentation i R) (r : ℕ→ℕ),
        StudentWins P r q g ↔ StudentWins P r q f) := by sorry
