-- Prove2me | Theorems.hex_7c.hex_f1.Thm_StudentTeacher976_Adaptivity_two_round_games_can_have_advice_hard_honest_refutation
-- name    : StudentTeacher976.Adaptivity.two_round_games_can_have_advice_hard_honest_refutation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T13:04:50.681185+00:00
-- url     : https://prove2.me/theorems/7cf11f74-5ca6-5816-b428-b395c1c36d6d
-- title:
--   Two-round winning games can still require hard honest refutation
-- statement:
--   Fix $i$ and assume the mission's decision-hardness hypothesis
--
--   $$\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   There exists an underlying total search relation $R$ with all the following properties:
--
--   1. It has a uniform two-round, one-query winning game:
--
--   $$R\in\mathrm{ST}^{\Sigma_i^p}[2,1].$$
--
--   2. Its canonical pair graph is outside the original advised decision class:
--
--   $$\{\langle x,y\rangle:R(x,y)\}\notin\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   3. For every faithful refutable presentation $P$ of this same $R$, no original-level advised word function supplies exact honest replies on all input/candidate pairs. There is no $F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ satisfying both
--
--   $$|F(\langle x,y\rangle)|=c_P(|x|),$$
--
--   $$P\bigl(x,y,F(\langle x,y\rangle)\bigr)\ \Longrightarrow\ R(x,y)$$
--
--   for every $x,y$.
--
--   The advice is one fixed string per encoded pair length, with one fixed oracle machine and polynomial clock. The two-round game covers every raw input, including the empty word, with exact certificate widths and polynomially bounded candidates.
--
--   This shows that the known next-level upper bound for globally honest refutation cannot generally be lowered to the original level even with polynomial advice, and even when the relation has a two-round winning student. It concerns teacher computation; the main separation of unbounded round budgets remains a separate obligation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 (underlying total relations and unrestricted teachers), Theorem1.4 p7 (decision hardness), §3.1 p19 (one-coordinate form of the witness-implication relation). Derived oracle-level sharpness result for honest refutation: the one-coordinate task has a two-round winning game but advice-hard verification under the stated hardness. This is not the unbounded-round separation itself.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.two_round_games_can_have_advice_hard_honest_refutation (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ∀ P : RefutablePresentation i R,
        ¬∃ F : Word→Word,InFPAdvice i F ∧ ∀ x y,
          (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
          (P.test x y (F (tup [x,y])) → R x y) := by sorry
