-- Prove2me | Theorems.hex_52.hex_9c.Thm_TCS500_Atlas_TCS6560
-- name    : TCS500.Atlas.TCS6560
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:22.21873+00:00
-- url     : https://prove2.me/theorems/529cf8b5-0f77-535a-b200-ca5d17d1130f
-- title:
--   Sakoda–Sipser problem (TCS-6560)
-- statement:
--   Do universal constants $C,k\ge 1$ exist such that, for every $n\ge 1$, every finite nonempty input alphabet $\Sigma$ and every two-way nondeterministic finite automaton A over $\Sigma$ with at most n states, there is a two-way deterministic finite automaton D over the same alphabet with at most $C(n+1)^{k}$ states satisfying $L(D)=L(A)$? Equivalence must hold on all finite input words, without a length bound.
--
--   The read-only input tape contains a left endmarker, a word $w\in \Sigma^{*}$, and a right endmarker. Each automaton has one head, initially on the left endmarker, a finite set Q of states with a designated initial state and designated halting accepting states. In each nonhalting configuration it uses its current state and the scanned symbol to choose a new state and a head displacement in $\{- 1,0,+1\}$; moves outside the endmarkers are forbidden. A missing transition rejects that branch. A word is accepted if some finite computation reaches an accepting state. Infinite nonaccepting branches do not count as acceptance. For a deterministic automaton there is at most one available transition in each state-symbol pair, and its unique infinite run, if any, rejects. There is no work tape, rewritable input, second head, stack, counter, randomness or advice. State count includes all control and halting states, but the bound is independent of word length and alphabet size. The target is existence of D for each A; computing D from A is not required to take polynomial time. Standard endmarker and stay-put conventions change these state bounds only by polynomial factors.
--
--   Prove the existence of universal constants C,k giving an equivalent 2DFA with at most $C(n+1)^{k}$ states for every n-state 2NFA, or prove that no such constants exist. In the negative direction, every proposed polynomial bound must fail on some source automaton; all language comparisons concern words of every length.
-- source:
--   TCS-6560, Sakoda–Sipser problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6560. William J. Sakoda; Michael Sipser Nondeterminism and the size of two way finite automata, STOC 1978, 275–286; original state-complexity questions, also documented in the cited survey https://doi.org/10.1145/800133.804357. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS6560).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6560 :
    AtlasA.TCS6560 := by sorry
