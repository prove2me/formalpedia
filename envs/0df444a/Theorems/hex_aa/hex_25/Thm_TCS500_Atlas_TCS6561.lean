-- Prove2me | Theorems.hex_aa.hex_25.Thm_TCS500_Atlas_TCS6561
-- name    : TCS500.Atlas.TCS6561
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:23.018695+00:00
-- url     : https://prove2.me/theorems/aa254501-056f-576c-9c4c-c2277cd3ee2c
-- title:
--   Decidability of every level of the dot-depth hierarchy (TCS-6561)
-- statement:
--   For every fixed integer $k\ge 0$, is there an algorithm that, given a deterministic finite automaton over a finite alphabet A, always halts and decides whether its language belongs to $DD_{k}(A)$, the k-th dot-depth level defined below?
--
--   For each finite nonempty alphabet A, let A* be its finite words, $\varepsilon$ the empty word, and $A+=A*\setminus \{\varepsilon\}$. Set $DD_{0}(A)=\{\varnothing ,\{\varepsilon\},A+,A*\}$. For a class C of languages over $A, Pol(C)$ consists of all finite unions of marked products $L_{0}a_{1}L_{1}\cdots a_{r} L_{r}$, where $r\ge 0$, each $a_{i}\in A$, and every $L_{i}\in C; r=0$ gives $L_{0}$. Let $Bool(C)$ be closure under finite union, finite intersection and complement relative to A*. Define $DD_{k+1}(A)$=Bool($Pol(DD_{k}(A))$). The input automaton is given by finite explicit tables, including its alphabet, initial state and accepting states; its accepted language is $L(M)$. The question quantifies $\forall k\exists a$ total Turing algorithm $A_{k}\forall M$, with $A_{k}(M)$=yes exactly when $L(M)\in DD_{k}(A)$. Each $A_{k}$ must handle arbitrary finite input alphabets. No polynomial-time or elementary-time bound is requested. This fixes the full integer levels and the four-language level-zero convention; it does not merge distinct concatenation hierarchies or leave the logical signature implicit. Use the [explicit encoding convention](https://vaclavrozhon.github.io/atlas/definitions.html#encoding).
--
--   Prove that membership in $DD_{k}$ is decidable for every fixed integer $k\ge 0$, with each decider handling all finite alphabets, or prove that membership is undecidable for at least one fixed level k. The positive statement does not require an effective procedure that takes k as an additional input.
-- source:
--   TCS-6561, Decidability of every level of the dot-depth hierarchy, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6561. Thomas Place; Marc Zeitoun Dot-depth three, return of the J-class, Inherited reference; introduction and Sections 3, 5–6; four-language basis and membership-to-covering reduction yield full level three https://arxiv.org/abs/2401.16195. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS6561).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6561 :
    AtlasA.TCS6561 := by sorry
