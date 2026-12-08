-- Prove2me | Theorems.hex_52.hex_87.Thm_TCS500_Atlas_TCS7243
-- name    : TCS500.Atlas.TCS7243
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:41.349712+00:00
-- url     : https://prove2.me/theorems/5287c993-aeaa-5a90-bb8d-62910ffc8e30
-- title:
--   Linear-size circuits for stable ternary compaction (TCS-7243)
-- statement:
--   Is there a universal constant $C\ge1$ such that, for every integer $n\ge1$, stable ternary compaction $S_n:\{0,1,2\}^n\to\{0,1,2\}^n$ is computable by a Boolean circuit with at most $Cn$ gates? The function deletes all symbols $2$, retains all symbols $0,1$ in their original relative order, and appends the deleted number of $2$s on the right. Circuits use the binary alphabet encoding and bounded-fan-in basis specified below, with no depth or uniformity restriction.
--
--   Encode symbols $0,1,2$ by $00,01,10$, respectively, using a fixed ordered pair of bits for each input position. A circuit for length $n$ is a finite acyclic directed Boolean circuit with $2n$ ordered input bits and $2n$ ordered output bits. Its non-input gates are binary AND, binary OR, unary NOT and optional constant-0 or constant-1 gates. Each such gate, including a constant gate, contributes one to size. Fan-out is unrestricted. Wires and output designations have no separate cost, and the same gate or input can feed multiple gates and outputs. The circuit is deterministic. It must be correct on every concatenation of valid input encodings; behavior on any input containing a pair $11$ is unrestricted. For $a=(a_1,\ldots,a_n)\in\{0,1,2\}^n$, let $i_1<\cdots<i_m$ be exactly the indices where $a_i\ne2$. The required output encodes $a_{i_1}\cdots a_{i_m}$ followed by $n-m$ copies of $2$. This definition includes $m=0$ and $m=n$. In particular, it preserves the relative order of a $0$ and a $1$; it does not sort them against each other. All output positions must be produced by one circuit and their gates are counted jointly. Let $\operatorname{CC}_{\mathrm{DM+c}}(S_n)$ be the minimum circuit size for the binary-encoded promise function. Here $\mathrm{DM+c}$ names the local convention above: constant gates count, unlike the free-constant $\mathrm{DM}$ convention in the shared glossary. The quantifiers are $\exists C\ge1\;\forall n\ge1\;\exists\mathcal C_n$, with $|\mathcal C_n|\le Cn$ and exact correctness on all valid inputs. The circuit may depend arbitrarily on $n$, and no algorithm constructing $\mathcal C_n$ is required. The circuit may compute on the individual encoding bits; it is not restricted to comparing or routing indivisible records.
--
--   Give a complete mathematically correct Lean-checked proof that $\operatorname{CC}_{\mathrm{DM+c}}(S_n)\le Cn$ for some universal $C$ and all $n\ge1$, or a complete Lean-checked proof of its negation $\forall C\ge1\;\exists n\ge1,\ \operatorname{CC}_{\mathrm{DM+c}}(S_n)>Cn$. The negative statement rules out every nonuniform family in the defined unrestricted Boolean model; a lower bound for comparators or indivisible-record routing does not suffice. A conditional result under an additional conjecture settles only that conditional version. A positive answer must retain the original order of the $0$s and $1$s, with an exact linear size bound rather than a bound multiplied by an unbounded iterated-logarithm factor.
-- source:
--   TCS-7243, Linear-size circuits for stable ternary compaction, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7243. Kenneth W. Regan Linear-size circuits for stable \(0,1<2\) sorting?, Author-posted problem, 19 July 2007; recursive definition and distinction from ordinary ternary sorting; accessed 2026-09-16 https://www.openproblemgarden.org/op/linear_size_circuits_for_stable_0_1_2_sorting. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS7243).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS7243 :
    AtlasA.TCS7243 := by sorry
