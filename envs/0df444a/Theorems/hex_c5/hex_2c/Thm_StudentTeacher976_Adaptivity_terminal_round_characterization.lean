-- Prove2me | Theorems.hex_c5.hex_2c.Thm_StudentTeacher976_Adaptivity_terminal_round_characterization
-- name    : StudentTeacher976.Adaptivity.terminal_round_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:05.736245+00:00
-- url     : https://prove2.me/theorems/c52c1070-fbd6-5380-9dd5-23adbf7e0fa7
-- title:
--   Winning games characterized by their fully refuted penultimate prefixes
-- statement:
--   Let $R$ have a level-$i$ refutable presentation with test $\varphi$ and legal reply width $b(|x|)$. Let $f$ be any causal batch student, with round budget $r$ and query budget $q$. Assume the effective round budget is positive at every input length. No computational hypothesis on the student or teacher is imposed.
--
--   Then $f$ wins the universal-history game if and only if the following terminal condition holds:
--
--   $$
--   \begin{gathered}
--   \text{for every input }x\text{ and every legal prefix }H\text{ of length }r(|x|)-1,\\
--   \bigl[\forall t<|H|\;\forall j<q(|x|),\
--   \neg\varphi(x,f(x,t,H_{<t})_j,H_{t,j})\bigr]\\
--   \Longrightarrow\exists j<q(|x|),\ R(x,f(x,|H|,H)_j).
--   \end{gathered}
--   $$
--
--   Every batch in the prefix has exactly the prescribed query count and every reply has the presentation's exact width. Internal indices start at zero; effective resources use the length-one values on the empty input.
--
--   The implication does not assert that a fully refuted prefix exists. This characterization separates the operational disjunction from the semantic validity of a terminal candidate, and supports causal presentation-transfer arguments.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 universal-history disjunction; §3.1 pp.19–20 normalization and termination before Claim3.1. Exact general terminal-history consequence of Definition1.2, retaining the explicit fully-refuted-prefix condition.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.terminal_round_characterization {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (f : Student) (r q : ℕ → ℕ) (hrpos : ∀ n,0<resource r n) :
    StudentWins P r q f ↔
      ∀ (x : Word) (H : List (List Word)),
        HistoryShape H.length (resource q x.length) (P.refutationLength.eval x.length) H →
        H.length+1=resource r x.length →
        (∀ t<H.length,∀ j<resource q x.length,
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) →
        ∃ j,j<resource q x.length ∧ R x ((f x H.length H).getD j []) := by sorry
