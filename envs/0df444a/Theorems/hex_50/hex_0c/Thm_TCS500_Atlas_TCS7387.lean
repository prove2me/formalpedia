-- Prove2me | Theorems.hex_50.hex_0c.Thm_TCS500_Atlas_TCS7387
-- name    : TCS500.Atlas.TCS7387
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:43.521603+00:00
-- url     : https://prove2.me/theorems/500ce716-980d-5cbb-a76b-637ee82aecb1
-- title:
--   Fast constant-factor fully dynamic edit distance (TCS-7387)
-- statement:
--   Does there exist an absolute constant $A\ge1$ and a randomized fully dynamic data structure that maintains two strings of length at most $N$, after polynomial preprocessing and in polynomial space, under arbitrary single-character insertions, deletions and substitutions, with expected amortized update time $(\log(2+N))^{O(1)}$ and constant query time, returning $D$ with $\operatorname{ED}(X,Y)\le D\le A\operatorname{ED}(X,Y)$ with probability at least $2/3$ at each specified query against an oblivious update sequence?
--
--   Fix a maximum length $N\ge2$ and alphabet $\Sigma=[N]$, with symbols occupying $O(\log N)$ bits. Both strings may be empty. An update identifies one string and a current position, then inserts one symbol into a gap, deletes one existing symbol, or replaces one symbol. Only valid updates keeping both lengths at most $N$ are required. Edit distance is the minimum number of unit-cost insertions, deletions and substitutions transforming one entire string into the other.
--
--   Preprocessing receives $N$ and the two initial strings, each as an array with one symbol per word and an explicit length. Use a word RAM with word width $w=\Theta(\log N)$ large enough to address the allowed polynomial storage. Use the [integer word instructions](https://vaclavrozhon.github.io/atlas/definitions.html#ram) at width $w$. A fresh independent uniform word costs one step. The data structure has a uniform finite program. For some absolute exponent $c$, preprocessing and storage are at most $N^c$. For every fixed finite legal sequence of $t$ updates, the expected total update cost, excluding preprocessing, is at most $C t(\log(2+N))^c$. Expectation is over the data structure's internal randomness.
--
--   The entire sequence of updates and query times is chosen independently of that randomness and of answers; this is the oblivious-adversary convention. At each fixed query time, the approximation inequalities hold with probability at least $2/3$. The statement does not require one probability event covering infinitely many queries or robustness to answer-dependent updates. The returned value is a numerical estimate only, not an alignment or edit script. Multiplicative approximation forces $D=0$ when the strings agree.
--
--   The factor $A$ is independent of maximum length, alphabet and the update history. Neither an $N^{o(1)}$ factor nor $N^{o(1)}$ update time implies the requested constant and polylogarithmic bounds. The alphabet and error/adversary conventions above make the imported editorial strengthening explicit.
--
--   Give a complete Lean-checked construction and proof of all stated space, initialization, update, query and approximation guarantees, or a Lean-checked refutation in this model. Bounds for substitutions only, small-distance promises, static strings, or subpolynomial rather than polylogarithmic update time are insufficient. A lower bound relying on an additional complexity hypothesis settles the negative answer only if that hypothesis is also proved.
-- source:
--   TCS-7387, Fast constant-factor fully dynamic edit distance, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7387. Tomasz Kociumaka; Anish Mukherjee; Barna Saha Approximating Edit Distance in the Fully Dynamic Model, Version 1, abstract, introduction and fully dynamic main theorem; insertion, deletion and substitution in either string. https://arxiv.org/abs/2307.07175. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/OrdersEdits.lean (TCS500.Full.D.dynamicEdit).

import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

theorem TCS500.Atlas.TCS7387 :
    TCS500.Full.D.dynamicEdit := by sorry
