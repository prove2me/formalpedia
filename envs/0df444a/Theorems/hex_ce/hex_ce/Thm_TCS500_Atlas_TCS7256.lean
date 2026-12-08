-- Prove2me | Theorems.hex_ce.hex_ce.Thm_TCS500_Atlas_TCS7256
-- name    : TCS500.Atlas.TCS7256
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:39.640439+00:00
-- url     : https://prove2.me/theorems/ceceb571-dd39-5fd6-bdd8-beca6e874831
-- title:
--   Reversible simulation in polynomial time and linear space (TCS-7256)
-- statement:
--   Does there exist one computable compiler $\mathcal C$ that maps every deterministic multitape Turing machine $M$ to a reversible multitape machine $R=\mathcal C(M)$ with the following simultaneous guarantees? For every $M$, there are a constant $c_M\ge1$ and an integer $d_M\ge1$ such that, on every input $x$ on which $M$ halts, $R$ halts with exactly the output pair $(x,M(x))$, clears its auxiliary tapes, and satisfies
--
--
--   $$
--   S_R(x)\le c_M S_M(x),\qquad T_R(x)\le c_M T_M(x)^{d_M}.
--   $$
--
--
--   On every input on which $M$ does not halt, $R$ must also fail to halt. The same $R$ must meet both bounds on every halting input. This is the previously selected polynomial-time, linear-space version of the source's broader simulation tradeoff question.
--
--   Each machine has a finite transition table, finitely many states, a finite tape alphabet containing 0, 1, a blank and delimiters, and a fixed finite number of two-way tapes with one head per tape. A transition reads the scanned symbols, writes symbols and moves each head by at most one cell. Tapes are indexed by integers, and all heads initially sit at a designated origin. The machine description lists these finite objects explicitly in a fixed effectively decodable binary syntax. Alphabet size, tape count and states may depend on the fixed machine but not on its input. There are no oracle, advice, random or external-storage tapes.
--
--   Initially the binary input $x$, with fixed delimiters, occupies consecutive cells of one tape; all other cells are blank. A halting run has a finite designated binary output $M(x)$, with delimiters on an output tape. A transition is a partial deterministic function on full configurations; a configuration with no next transition is terminal. The full configuration includes the state, every tape's contents and every head position. A simulator must implement the stated terminal-output convention on its intended input runs.
--
--   A machine is reversible if its partial one-step map is injective on its entire configuration space: whenever transitions from configurations $u$ and $v$ produce the same configuration, $u=v$. Thus no step may merge two different predecessor configurations. This property concerns the finite machine's full transition semantics, not just the particular run from a blank workspace. Halting states have no outgoing step; injectivity does not require every configuration to have a predecessor. Reversibility is logical reversibility of a classical machine, not a physical energy model or a quantum operation.
--
--   For a halting run, $S_M(x)$ is the number of distinct tape cells initially occupied or visited during the entire run, summed over all tapes, with a minimum of 1. A cell still counts if it is later erased. Input, output, delimiter, history and work cells all count. Let
--
--
--   $$
--   T_M(x)=\max\{1,|x|,\text{number of transitions before halting}\}.
--   $$
--
--
--   Define $S_R,T_R$ in exactly the same way. This is a per-input resource comparison, not a comparison of unrelated worst-case inputs of a given length. Finite control is part of the fixed machine description, while every tape cell used at run time is included. No additional initially full catalytic tape is supplied for free.
--
--   At termination, the simulator has two designated output tracks or tapes containing the original $x$ and $M(x)$, with the fixed delimiters, and all auxiliary tape contents are blank. Retaining $x$ is essential: different inputs can yield the same $M(x)$, but a reversible computation cannot merge their histories into an identical final configuration. The output pair is required exactly; leaving a computation-history string as garbage is not accepted. The simulator need only preserve the partial function in this input-preserving sense, rather than reproduce each intermediate configuration of $M$.
--
--   The compiler is a single total deterministic computable function on valid machine descriptions; its compilation time is unrestricted. It outputs a finite reversible machine description, with no dependence on the later input $x$. Neither the compiler nor the simulator is given the eventual halting time or space use as an extra input. The constants $c_M,d_M$ may depend on $M$, but are fixed before quantifying over all $x$. No halting-time or resource bound is required on divergent runs beyond preservation of nontermination. A simulator chosen separately for every individual input would not satisfy the compiler requirement.
--
--   Give a complete Lean-checked proof or refutation of the existence of this compiler. A positive answer must establish total computability of compilation, reversibility of every output machine on its full configuration space, preservation of the partial function and nontermination behavior, clean input-preserving output, and the two simultaneous per-input resource bounds. A negative answer must prove that no compiler can satisfy these requirements for all machines and inputs; failure of one known construction does not suffice. Separate simulators achieving the time and space bounds independently do not settle the conjunction. A lower bound only for reversible pebble games, an oracle-relative simulation model or circuits does not refute unrestricted reversible multitape simulation. The resource requirements are exact asymptotic claims, without additive numerical tolerance.
-- source:
--   TCS-7256, Reversible simulation in polynomial time and linear space, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7256. Paul Vitányi Time, Space, and Energy in Reversible Computing, Computing Frontiers 2005 survey; §2 (reversible machines and compiler), §4 (tradeoff and main open problem, PDF p.5), and later discussion of unknown simulation time. Source seeks almost-linear time and space; this card retains its earlier weaker polynomial-time/O(S)-space target. https://homepages.cwi.nl/~paulv/papers/wrc05.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Reversible.lean (Atlas500.GroupC.TCS7256).

import Definitions.hex_7b.hex_22.Def_TCS500_C_Algorithms

theorem TCS500.Atlas.TCS7256 :
    Atlas500.GroupC.TCS7256 := by sorry
