-- Prove2me | Theorems.hex_5b.hex_a4.Thm_TCS500_Atlas_TCS7337
-- name    : TCS500.Atlas.TCS7337
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:44.883523+00:00
-- url     : https://prove2.me/theorems/5ba42c69-1a4f-5b7f-b958-9e96fd684c75
-- title:
--   Sharp register lower bound for obstruction-free set agreement (TCS-7337)
-- statement:
--   For every integer pair $n>k\ge1$, must any deterministic obstruction-free one-shot $k$-set-agreement protocol for $n$ named processes use at least $n-k+1$ shared atomic read/write registers? Equivalently, is $R(n,k)\ge n-k+1$ throughout the domain, with $R$ and the register, validity and progress conventions below? The matching upper bound is known; no restriction on register width or local computation is added.
--
--   Fix $n>k\ge1$. There are $n$ processes with distinct known identifiers $1,\ldots,n$; each knows $n,k$ and initially knows only its own input in $[n]$, not other processes' inputs. A protocol may depend on $n,k$, and is given by finite deterministic programs with unbounded private storage and no bound on finite local computation. No uniform procedure generating protocols for different $n,k$ is required. A process may invoke the task at most once; it participates when it invokes, and may decide at most once, after which it stops. Any subset may participate.
--
--   The only communication is through a fixed array of $r\ge0$ shared multiwriter/multireader registers with common names $1,\ldots,r$. Every process can read and write every register. A register stores a finite binary string of unrestricted length; one atomic read returns its entire current string, and one atomic write replaces that string. Initial shared contents may depend on $n,k$ and the protocol but are fixed independently of the input assignment and participation. All shared storage is in these counted registers. A scheduled process takes a local computation step, including invocation or decision, or performs one atomic read or write with a finite local update; no stronger shared primitive, random choice, clock, or failure detector is supplied.
--
--   An execution is any finite or infinite interleaving of such steps; a process may stop forever at any point, representing a crash, with no fairness or timing assumption. In every finite execution prefix, each decided value must be the input proposed by a process that has already invoked, and at most $k$ distinct values may have been decided.
--
--   Obstruction-freedom requires that, from every reachable configuration, every participating undecided process $p$ decides after finitely many further own steps if only $p$ is scheduled thereafter. Other processes may subsequently resume, so safety must also hold under every extension. Register widths, private storage and running time are uncharged.
--
--   Define $R(n,k)$ as the least integer $r$ for which a protocol satisfies these requirements for every assignment of inputs and every schedule. A finite sufficient $r$ is known, so this minimum exists.
--
--   Prove the register lower bound in Lean for all $n>k\ge1$ under the stated validity and obstruction-freedom requirements, or give one admissible pair and a correct protocol using at most $n-k$ registers.
-- source:
--   TCS-7337, Sharp register lower bound for obstruction-free set agreement, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7337. Faith Ellen; Rati Gelashvili; Leqi Zhu Revisionist Simulations: A New Approach to Proving Space Lower Bounds, SIAM Journal on Computing 53(4), pp. 1039–1084, published 1 August 2024. Publisher abstract explicitly states the obstruction-free register lower bound and remaining gap. Detailed model and conjecture were checked in the separately identified preprint; journal full text was not accessible. https://epubs.siam.org/doi/10.1137/20M1322923. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Shared.lean (AtlasA.Shared.TCS7337).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS7337 :
    AtlasA.Shared.TCS7337 := by sorry
