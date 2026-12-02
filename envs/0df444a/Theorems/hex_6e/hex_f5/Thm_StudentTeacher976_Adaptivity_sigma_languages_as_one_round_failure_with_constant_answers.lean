-- Prove2me | Theorems.hex_6e.hex_f5.Thm_StudentTeacher976_Adaptivity_sigma_languages_as_one_round_failure_with_constant_answers
-- name    : StudentTeacher976.Adaptivity.sigma_languages_as_one_round_failure_with_constant_answers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:32:01.363826+00:00
-- url     : https://prove2.me/theorems/6ef5fb17-4a22-535b-bc21-559586200378
-- title:
--   Every next-level Sigma language is a one-round failure set with constant valid answers
-- statement:
--   Let $i\ge0$ and let $L\in\Sigma_{i+1}^p$ be any binary-word language. There exist a total refutable relation $R$, a faithful level-$i$ presentation $P$, and a uniform level-$i$ student $f$ with full one-round, one-query shape such that
--
--   $$\forall x\quad R(x,1),\qquad
--   R(x,\epsilon)\quad\Longleftrightarrow\quad x\notin L,$$
--
--   and the failure set of this particular student is EXACTLY $L$:
--
--   $$x\in L\quad\Longleftrightarrow\quad
--   \exists z\in\{0,1\}^{c_P(|x|)}\quad\neg P(x,f(x,0,\varnothing)_0,z).$$
--
--   Equivalently, there exists a fully refuted complete legal one-round, one-query history precisely for inputs in $L$. The one relevant candidate is the empty word. Here $1$ denotes the one-bit true word, and the whole relation has this same fixed valid answer on every input.
--
--   No decision-hardness assumption or global winning assumption is used. The student's program and polynomial clock are fixed before all inputs, and it rejects after the one-round budget. Exact certificate widths include zero, and empty raw inputs are included.
--
--   Thus next-level existential languages already occur as failure sets of one-round uniform students, even when another student solves the underlying relation by an immediate constant answer. This is expressivity of the supplied student's behavior, not a lower bound against all students for that relation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2 p.7 universal-history winning and §3.1 p.19 next-level existential languages represented by original-level witness predicates. Derived exact one-round failure realization, using a total refutable relation with an additional always-valid answer. This complements the upper bound on fully refuted history languages; it is not the source round separator.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sigma_languages_as_one_round_failure_with_constant_answers (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1)) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R) (f : Student),
      UniformStudent i f ∧ StudentShape P (fun _ => 1) (fun _ => 1) f ∧
      (∀ x,R x [true]) ∧ (∀ x,R x [] ↔ x∉L) ∧
      ∀ x,x∈L ↔ ∃ H : List (List Word),
        HistoryShape 1 1 (P.refutationLength.eval x.length) H ∧
        ∀ t,t<1 → ∀ j,j<1 →
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := by sorry
