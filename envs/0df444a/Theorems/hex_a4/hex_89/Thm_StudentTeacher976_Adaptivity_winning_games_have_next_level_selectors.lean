-- Prove2me | Theorems.hex_a4.hex_89.Thm_StudentTeacher976_Adaptivity_winning_games_have_next_level_selectors
-- name    : StudentTeacher976.Adaptivity.winning_games_have_next_level_selectors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:19:33.49314+00:00
-- url     : https://prove2.me/theorems/a489f372-335d-5a47-a996-cdc2d197d2b5
-- title:
--   Polynomial-length winning games have selectors with one additional oracle level
-- statement:
--   Let $i\ge0$, let $R$ be a binary-word relation, and let $r,q$ be length functions computable in polynomial time on unary lengths. If one uniform $\mathrm{FP}^{\Sigma_i^p}$ student wins a faithful refutable presentation of $R$ within those round and parallel-query budgets, then there is a uniform selector one oracle level higher:
--
--   $$
--   R\in\mathrm{ST}^{\Sigma_i^p}[r,q]
--   \quad\Longrightarrow\quad
--   \exists F\in\mathrm{FP}^{\Sigma_{i+1}^p}\;\forall x\;R(x,F(x)).
--   $$
--
--   The machine and its oracle and polynomial clock are fixed before the input. The conclusion holds for every input, including the empty word; the game uses the mission's length-one convention there. No monotonicity, unboundedness or sublinearity assumption on $r$, and no extra advice, is needed.
--
--   This gives an operational upper bound for winning games. The stronger oracle is used to find counterexamples to unsuccessful candidates. It does not produce a counterexample finder in the student's original oracle class, and hence does not resolve the main separation's missing presentation bridge.
--
--   **Formalization Note.** This is a derived consequence of the game definition, using bounded search-to-decision, rather than a separately numbered theorem of the pinned submission.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), Definitions1.1–1.2 pp.6–7, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf; derived operational upper bound by computing legal refutations. Counterexample search follows Barak, Introduction to Theoretical Computer Science, §16.1 Theorem16.1 and Algorithm16.2, printedpp.503–505/PDFpp.3–5, https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.winning_games_have_next_level_selectors (i : ℕ) (R : SearchRelation) (r q : ℕ → ℕ)
    (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hgame : R∈ST i r q) :
    ∃ F : Word → Word,InFP (i+1) F ∧ ∀ x,R x (F x) := by sorry
