-- Prove2me | Theorems.hex_bc.hex_6f.Thm_StudentTeacher976_Adaptivity_next_level_total_search_selector
-- name    : StudentTeacher976.Adaptivity.next_level_total_search_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:33:02.018159+00:00
-- url     : https://prove2.me/theorems/bc6faa63-fe59-5358-a910-95eed0e820af
-- title:
--   A total bounded search task has a selector with an oracle one level higher
-- statement:
--   Let $i\ge0$ and let $T(x,y)$ be a total binary-word search relation. Assume its encoded graph is in $\Delta_{i+1}^p$ and one polynomial $b$ bounds the length of every valid answer:
--
--   $$
--   \forall x\;\exists y:\ T(x,y),\qquad
--   T(x,y)\Longrightarrow |y|\le b(|x|).
--   $$
--
--   Then there is a uniform selector using an oracle one level higher:
--
--   $$
--   \exists G\in\mathrm{FP}^{\Sigma_{i+1}^p}\;\forall x:\ T(x,G(x)).
--   $$
--
--   The selector uses one fixed oracle language, machine and polynomial clock before all inputs. No advice, hierarchy-collapse assumption or decision-hardness assumption is used. Totality includes every raw input, including the empty word.
--
--   This is the oracle form of bounded search-to-decision. It gives an upper bound with the higher oracle level in the conclusion, while the mission's unresolved branch concerns absence of selectors at the original level.
-- source:
--   Boaz Barak, Introduction to Theoretical Computer Science, §16.1 Theorem16.1 and Algorithm16.2, printedpp.503–505/PDFpp.3–5, https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf. Total-input oracle version of the prefix-extension algorithm, relativized to a fixed Sigma_i oracle and using exact padded answer packets for variable answer lengths. Mission context: Ježil–Tsintsilidas, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1p6 and §3.1p19 bounded oracle-verifiable witnesses.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.next_level_total_search_selector (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,T x y → y.length≤b.eval x.length) :
    ∃ G : Word → Word,InFP (i+1) G ∧ ∀ x,T x (G x) := by sorry
