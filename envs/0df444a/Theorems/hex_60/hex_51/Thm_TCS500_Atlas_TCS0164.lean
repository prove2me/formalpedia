-- Prove2me | Theorems.hex_60.hex_51.Thm_TCS500_Atlas_TCS0164
-- name    : TCS500.Atlas.TCS0164
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:30.091654+00:00
-- url     : https://prove2.me/theorems/60515f5c-624e-5883-bed4-d8032d1e6909
-- title:
--   Decidability of equivalence for unambiguous context-free grammars (TCS-0164)
-- statement:
--   Is it decidable, given two finite context-free grammars $G_1,G_2$ over the same finite terminal alphabet and promised that both are unambiguous, whether $L(G_1)=L(G_2)$?
--
--   A context-free grammar $G=(V,\Sigma,P,S)$ has finite disjoint sets of nonterminals $V$ and terminals $\Sigma$, a start symbol $S\in V$, and a finite set of productions $A\to u$, with $A\in V$ and $u\in(V\cup\Sigma)^*$. Empty right-hand sides and unit productions are allowed. A parse tree is a finite ordered rooted tree with root $S$ whose nonterminal nodes expand by productions; its terminal leaves read from left to right form the generated word, possibly empty. The language $L(G)\subseteq\Sigma^*$ consists of words with such a tree. Unambiguous means at most one parse tree for each word, not at most one order of expanding a fixed tree. Both grammars, alphabet lists and full production strings are explicit finite inputs with binary symbol identifiers and delimiters; duplicate written productions are identified. The decision algorithm is one deterministic Turing machine that terminates on every syntactically valid pair and is correct whenever both grammars satisfy the promise. On pairs violating the promise it may return either answer. Invalid syntax may be rejected. It receives no proof of unambiguity and need not decide that promise. There is no running-time bound, determinism promise for the grammars or restriction to regular or unary languages.
--
--   Provide a Lean proof that such a decision machine exists, or a Lean proof that the promised equivalence problem is undecidable. A result for deterministic pushdown presentations, comparison with only a finite automaton, or a semidecision procedure for inequivalence does not settle the complete two-grammar question.
-- source:
--   TCS-0164, Decidability of equivalence for unambiguous context-free grammars, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0164. Antoine Amarilli Antoine Amarilli: research questions, Section “Equivalence of unambiguous context-free grammars”; exact promise and language-equality question, with “Last seen open: 2025”. Page read 13 September 2026. https://a3nm.net/work/research/questions/#equivalence-of-unambiguous-context-free-grammars. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS0164).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS0164 :
    AtlasA.TCS0164 := by sorry
