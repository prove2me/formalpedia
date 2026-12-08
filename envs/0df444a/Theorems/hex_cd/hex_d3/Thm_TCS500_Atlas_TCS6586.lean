-- Prove2me | Theorems.hex_cd.hex_d3.Thm_TCS500_Atlas_TCS6586
-- name    : TCS500.Atlas.TCS6586
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:30.583946+00:00
-- url     : https://prove2.me/theorems/cdd31589-edd6-5736-88cd-2054a3794ce4
-- title:
--   Deterministic linear-time static dictionaries (TCS-6586)
-- statement:
--   Is the following proposition true? For every fixed integer $d\ge 1$ there are uniform deterministic construction and query programs $A_{d},Q_{d}$ and a constant $C_{d}\ge 1$ such that, for every $n\ge 2$, every word length $\lceil \log _{2}(n+1)\rceil \le w\le d\lceil \log _{2}(n+1)\rceil$, and every n-record input with distinct w-bit integer keys and w-bit values, $A_{d}$ builds a static dictionary in at most $C_{d} n$ operations and $C_{d} n$ words of total space, and $Q_{d}$ answers every membership-and-value query in at most $C_{d}$ operations.
--
--   The universe is $U_w=\{0,\ldots,2^w-1\}$. An input is a list of n pairs $(x_{i},v_{i})\in U_{w}\times U_{w}$ with pairwise distinct $x_{i}$ and arbitrary $v_{i}$; the input order is unrestricted. On query $q\in U_{w}$ the output is $(1,v_{i})$ if $q=x_{i}$ and $(0,0)$ if q is absent. The stored set and values do not change after construction. The machine is a sequential word RAM with w-bit registers and cells. The primitive unit-cost instructions are memory reads and writes, copies, comparisons, conditional branches, addition and subtraction modulo $2^w$, multiplication returning the full product in two words, integer quotient and remainder of two words with nonzero divisor, bitwise Boolean operations, and logical shifts. A shift by at least w returns zero; otherwise shifted-out bits are discarded. Addresses may occupy a fixed number of words, and all operations computing them are charged. Programs have finitely many instructions and constants, may receive n and w, and contain no input-size or word-size advice, random instruction, free table or special hashing primitive. Every table, parameter computation, memory initialization and output write performed by construction counts toward its time; input storage, the resulting dictionary and temporary storage count toward its space. Query reads the constructed representation and may use temporary workspace, with every operation charged; all retained information about the input is in the counted representation. The query must be correct on every q, including absent keys. Programs and constants may depend on d but not on n, w, the input or query. This spells out the saved $w=\Theta (\log  n)$ convention as a claim for every fixed polynomial-size universe; Pagh’s broader arbitrary-word-length formulation is not asserted equivalent here.
--
--   Prove the proposition with deterministic algorithms meeting all three bounds for every fixed d, or disprove it for at least one fixed d. The negation says that no pair of admissible correct programs has simultaneously linear worst-case construction time, linear total space and constant worst-case query time for all inputs in that word-length range. Failure of a particular hash family, an average-input lower bound, or a lower bound in a comparison-only model is not that negation.
-- source:
--   TCS-6586, Deterministic linear-time static dictionaries, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6586. Rasmus Pagh Faster Deterministic Dictionaries, BRICS RS-99-48, December; §1 dictionary and word-RAM model; Theorem 4 for w=O(log n); weak nonuniformity pertains to the extension to arbitrary word lengths https://www.brics.dk/RS/99/48/BRICS-RS-99-48.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/StaticData.lean (TCS500.Full.D.staticDictionary).

import Definitions.hex_23.hex_24.Def_TCS500_D_Strings

theorem TCS500.Atlas.TCS6586 :
    TCS500.Full.D.staticDictionary := by sorry
