-- Prove2me | Theorems.hex_84.hex_9b.Thm_TCS500_Atlas_TCS4245
-- name    : TCS500.Atlas.TCS4245
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:08.825506+00:00
-- url     : https://prove2.me/theorems/849b9d29-6913-550d-ba94-ee16cbca8ebb
-- title:
--   Parity games in polynomial time (TCS-4245)
-- statement:
--   Does there exist a deterministic Turing machine $A$ and integers $C,c\geq1$ such that, for every encoded finite parity game $G$ and starting vertex $s$, $A$ decides whether Even has a winning strategy from $s$ within $C(N+1)^c$ steps, where $N$ is the full input length defined below?
--
--   A parity game has vertices $V=\{1,\ldots,n\}$, with $n\geq1$, an edge relation $E\subseteq V\times V$, an owner function $o:V\to\{\mathrm{Even},\mathrm{Odd}\}$, and priorities $p:V\to\mathbb N$, where $\mathbb N=\{0,1,2,\ldots\}$. Each vertex has at least one outgoing edge; self-loops are allowed. The designated start is $s\in V$. An infinite play is a sequence $(v_i)_{i\geq0}$ with $v_0=s$ and $(v_i,v_{i+1})\in E$ for every $i$. The owner of $v_i$ chooses $v_{i+1}$; ownership need not alternate along an edge. Both players see the entire finite history and there are no chance moves. Let $I=\{d\in\mathbb N:p(v_i)=d\text{ for infinitely many }i\}$. This set is finite and nonempty. Even wins precisely when $\min I$ is even, and Odd wins otherwise.
--
--   A strategy for a player assigns a legal successor to every finite valid history ending at a vertex owned by that player. A play is consistent with the strategy if it follows the prescribed successor at each such vertex. Even has a winning strategy from $s$ if there exists a strategy for which every consistent infinite play starting at $s$ is won by Even. Strategies and infinite plays are quantified mathematical objects; neither is supplied as input. A positional strategy depends only on the current vertex, but the target does not assume positionality in its definition.
--
--   For a nonnegative integer $a$, let $\operatorname{code}(a)=1^b0\operatorname{bin}(a+1)$, where $b$ is the length of the binary expansion without leading zeroes. Encode a game by $1^n0$, followed by its $n^2$ adjacency bits in row order, $n$ owner bits (0 for Even and 1 for Odd), then $\operatorname{code}(p(1)),\ldots,\operatorname{code}(p(n)),\operatorname{code}(s)$, with no trailing bits. The input length $N$ includes every priority bit. Invalid encodings are rejected within the same polynomial time bound. The machine is one uniform deterministic multitape Turing machine with a fixed finite program, finite tape alphabet and no oracle or advice; each transition costs one step. All arithmetic and input processing count toward time. The same $A,C,c$ must work for every arena and all priority values, with no fixed bound on the number or magnitude of priorities.
--
--   Give a complete Lean-verified proof of the stated existence proposition or its logical negation. A positive answer must specify a uniform algorithm and prove its termination, correctness for all valid games and polynomial bit-time bound, including rejection of malformed inputs. A negative answer must exclude every such polynomial-time decider for the full problem. A lower bound for a particular algorithm, automaton representation or restricted collection of methods does not prove that negation. Bounds whose polynomial exponent depends on the number of priorities, experimental performance, and conditional theorems do not settle the unconditional target.
-- source:
--   TCS-4245, Parity games in polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4245. Erich Grädel; Benedikt Pago; Wied Pakusa The Model-Theoretic Expressiveness of Propositional Proof Systems, CSL 2017, §5.2, printed page 27:15 / PDF page 15: winning-region question and Theorem 21; full passage checked. https://doi.org/10.4230/LIPIcs.CSL.2017.27. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Graphs.lean (AtlasA.TCS4245).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS4245 :
    AtlasA.TCS4245 := by sorry
