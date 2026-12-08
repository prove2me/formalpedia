-- Prove2me | Theorems.hex_c6.hex_ba.Thm_TCS500_Atlas_TCS7406
-- name    : TCS500.Atlas.TCS7406
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:42.924491+00:00
-- url     : https://prove2.me/theorems/c6ba09c7-4a54-5488-9ee1-e70d25a7c88a
-- title:
--   Complement closure of conjunctive languages (TCS-7406)
-- statement:
--   For every finite alphabet $\Sigma$ and every conjunctive grammar G over it, does there exist a conjunctive grammar H over the same terminal alphabet with
--
--   $$
--   L(H)=\Sigma^*\setminus L(G)\,?
--   $$
--
--   A conjunctive grammar has a finite terminal alphabet $\Sigma$, a disjoint finite set N of nonterminals, a start symbol S, and finitely many rules $A\to\alpha_1\mathbin{\&}\cdots\mathbin{\&}\alpha_k$, with $k\ge1$ and $\alpha_i\in(\Sigma\cup N)^*$. Interpret a terminal as its singleton language, a word of symbols as concatenation of their languages, a conjunction as intersection, and alternative rules for A as union. The language tuple is the least fixed point of these monotone equations, equivalently the union of their iterations starting with empty nonterminal languages. An empty right-hand-side word denotes $\{\varepsilon\}$; a nonterminal with no rules denotes the empty language. No negation appears in the grammar. The complement is relative to all finite words over the declared alphabet, including the empty word. H may use arbitrarily many new nonterminals and rules. The target is closure of the language class: no computable transformation, grammar-size bound, linearity or unambiguity requirement is added. Boolean grammars may use negation and have different semantic issues; their complement properties do not provide a conjunctive grammar automatically. Linear conjunctive grammars restrict each conjunct to at most one nonterminal and are not the full class in this question.
--
--   Prove the closure statement in Lean, with an equivalent conjunctive grammar for every input language, or give a conjunctive grammar and prove that its complement has no conjunctive grammar whatsoever. Showing that a complement is not context-free, not linear, or not unambiguous does not prove non-closure of the full conjunctive class.
-- source:
--   TCS-7406, Complement closure of conjunctive languages, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7406. Alexander Okhotin Conjunctive and Boolean grammars: The true general case of the context-free grammars, §2 semantics and survey discussion; indexed publisher text checked. https://www.sciencedirect.com/science/article/abs/pii/S157401371300018X. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS7406).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7406 :
    AtlasA.TCS7406 := by sorry
