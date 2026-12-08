-- Prove2me | Theorems.hex_59.hex_c5.Thm_TCS500_Atlas_TCS0167
-- name    : TCS500.Atlas.TCS0167
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:26.775948+00:00
-- url     : https://prove2.me/theorems/59c59c04-5244-56f5-82ad-2c3156ecbeef
-- title:
--   Primitive words and context-freeness (TCS-0167)
-- statement:
--   For every finite alphabet $\Sigma$ with $|\Sigma|\ge2$, is the language
--
--   $$
--   \operatorname{Prim}(\Sigma)=\{w\in\Sigma^+ : \text{there are no }u\in\Sigma^+,\ k\ge2\text{ with }w=u^k\}
--   $$
--
--    not context-free?
--
--   An alphabet is a finite set of symbols. A word is a finite sequence of symbols; $\Sigma^*$ includes the empty word and $\Sigma^+$ excludes it. The power $u^k$ is the concatenation of $k$ copies of $u$, where $k$ is an integer. All one-letter words are primitive. A context-free grammar consists of a finite set $V$ of nonterminals disjoint from $\Sigma$, a start symbol $S\in V$, and a finite set of rules $A\to x$ with $A\in V$ and $x\in(V\cup\Sigma)^*$. Its language is the set of all terminal words derivable from $S$ by finitely many applications of rules. Empty productions, unit productions and ambiguity are allowed. The assertion is that no such grammar has language exactly $\operatorname{Prim}(\Sigma)$, for every allowed alphabet. It concerns all word lengths, with no algorithmic size or running-time parameter. Nonprimitive words are excluded even when their repeated root is itself nonprimitive.
--
--   Provide a Lean proof that the primitive-word language is non-context-free for every finite alphabet of size at least two, or a Lean counterexample consisting of an allowed alphabet and a context-free grammar generating exactly its primitive words. Excluding only unambiguous grammars, deterministic grammars or grammars of bounded size is insufficient.
-- source:
--   TCS-0167, Primitive words and context-freeness, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0167. Antoine Amarilli Antoine Amarilli: research questions, Section “Context-freeness of primitive words”; all finite alphabets with more than one letter. Read 13 September 2026. https://a3nm.net/work/research/questions/#context-freeness-of-primitive-words. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS0167).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS0167 :
    AtlasA.TCS0167 := by sorry
