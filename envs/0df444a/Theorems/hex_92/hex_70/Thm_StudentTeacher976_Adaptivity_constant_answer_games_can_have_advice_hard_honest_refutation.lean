-- Prove2me | Theorems.hex_92.hex_70.Thm_StudentTeacher976_Adaptivity_constant_answer_games_can_have_advice_hard_honest_refutation
-- name    : StudentTeacher976.Adaptivity.constant_answer_games_can_have_advice_hard_honest_refutation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:26:17.715036+00:00
-- url     : https://prove2.me/theorems/9270c113-9cc8-5ce9-8c62-43650c7b75a4
-- title:
--   Even constant-answer one-round games can require hard global honest refutation
-- statement:
--   Assume the mission's exact level-$i$ decision-hardness condition
--
--   $$\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   There exists a total, polynomially bounded relation $R$ with an immediate fixed answer on every input:
--
--   $$\forall x\quad R(x,1).$$
--
--   Here $1$ denotes the one-bit true word. The SAME relation belongs to every positive constant-round, single-query game class, including one round:
--
--   $$\forall k\ge1\quad R\in\mathrm{ST}^{\Sigma_i^p}[k,1].$$
--
--   Nevertheless, its full encoded pair graph is outside the original advised decision class. Moreover, for EVERY faithful refutable presentation $P$ of $R$, no original-level advised word function supplies globally exact honest replies. There is no $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ satisfying, for every input and candidate,
--
--   $$|F(\langle x,y\rangle)|=c_P(|x|),\qquad
--   P(x,y,F(\langle x,y\rangle))\ \Longrightarrow\ R(x,y).$$
--
--   The program, oracle, clock and one advice word per encoded pair length are fixed before all inputs. All game memberships cover empty raw inputs and use exact reply widths.
--
--   This strengthens the two-round refutation-hardness example to a relation with an immediate pure constant selector. Thus full graph and global refutation hardness alone need not express any difficulty in finding an answer or any round-class separation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7 and §3.1 pp.19–21: total refutable relations, uniform students and teacher refutations. Derived strengthening of the operational teacher-hardness example, isolating full-graph complexity from finding an answer. The relation is explicitly constructed from a hard Sigma-language witness presentation; it is not asserted to be the source separator.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.constant_answer_games_can_have_advice_hard_honest_refutation (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,(∀ x,R x [true]) ∧
      (∀ k : ℕ,0<k → R∈ST i (fun _ => k) (fun _ => 1)) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ∀ P : RefutablePresentation i R,
        ¬∃ F : Word→Word,InFPAdvice i F ∧ ∀ x y,
          (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
          (P.test x y (F (tup [x,y])) → R x y) := by sorry
