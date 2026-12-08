-- Prove2me | Theorems.hex_81.hex_46.Thm_TCS500_Atlas_TCS0138
-- name    : TCS500.Atlas.TCS0138
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:39.497509+00:00
-- url     : https://prove2.me/theorems/814684e1-dbc2-504b-83a0-bd5326153159
-- title:
--   Deterministic separability of nondeterministic timed languages (TCS-0138)
-- statement:
--   Is there a deterministic algorithm that, given two nondeterministic timed automata $A,B$ with epsilon transitions over the same finite alphabet, always halts and decides whether there exists a deterministic timed automaton $S$ such that $L(A)\subseteq L(S)$ and $L(S)\cap L(B)=\varnothing$? Languages contain finite timed words. The separator may use any finite number of clocks and any finite integer constants: no resource bound is supplied or fixed in advance.
--
--   A finite timed word over a finite alphabet $\Sigma$ is $(a_1,t_1)\cdots(a_n,t_n)$, where $n\geq0$, $a_i\in\Sigma$, and $0\leq t_1\leq\cdots\leq t_n$ are real timestamps. Equal timestamps and the empty word are allowed.
--
--   A timed automaton has finite sets of locations $Q$, clocks $X$, initial locations $I\subseteq Q$, final locations $F\subseteq Q$, and transitions $(p,a,\phi,Y,q)$. Here $a\in\Sigma\cup\{\varepsilon\}$, $Y\subseteq X$, and $\phi$ is a Boolean combination of true, false, $x\mathrel{\sim} z$, and $x-y\mathrel{\sim} z$, with clocks $x,y$, integer $z$, and $\sim\in\{=,<,\leq,>,\geq\}$. There are no location invariants. All sets, transitions and guard formulas are explicitly encoded, with signed binary integer constants.
--
--   A run starts at time 0 in an initial location with all clocks zero. Time may advance by any nonnegative real amount, adding that amount to every clock. A transition can then fire when its guard is true; it changes the location and resets precisely the clocks in $Y$ to zero. Its label and absolute firing time form an event. A finite run is accepting when its final location belongs to $F$. The language $L(A)$ consists of the timed words obtained from accepting runs by deleting all epsilon-labeled events and preserving the timestamps of all other events. Arbitrarily many but finitely many epsilon steps, including before the first and after the last visible event, are allowed.
--
--   A deterministic separator has exactly one initial location, no epsilon transitions, and at most one enabled transition for each location, input letter and clock valuation. Incomplete transition relations are permitted and a missing transition rejects. Equivalently one can merge overlapping guards when their target location and reset set coincide. The number of locations, number of clocks and magnitudes of constants can all depend on the input pair.
--
--   The decision algorithm is one ordinary deterministic Turing machine on the finite descriptions and must halt on every valid pair; no complexity bound or disjointness promise is imposed. A pair with intersecting languages necessarily has answer no. Malformed descriptions can be rejected.
--
--   A complete Lean-checked proof of decidability for this input model and unrestricted finite separators, or a Lean-checked proof of its undecidability. Decidability for each fixed clock bound does not supply a decision algorithm for the unrestricted problem; the algorithm must also terminate on negative instances.
-- source:
--   TCS-0138, Deterministic separability of nondeterministic timed languages, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0138. Lorenzo Clemente Deterministic separability of nondeterministic timed languages, Question 20.2 https://automata.exchange/20.02-deterministic-separability-of-nondeterministic-timed-languages/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Languages.lean (AtlasA.TCS0138).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS0138 :
    AtlasA.TCS0138 := by sorry
