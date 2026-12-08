-- Prove2me | Theorems.hex_8e.hex_4c.Thm_TCS500_Atlas_TCS6537
-- name    : TCS500.Atlas.TCS6537
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:41.474496+00:00
-- url     : https://prove2.me/theorems/8e4c1efb-39e0-576d-9833-720c43b1ba08
-- title:
--   Expected linear-time integer sorting for every word length (TCS-6537)
-- statement:
--   Does there exist a uniform Las Vegas word-RAM algorithm and a constant $C$ such that, for every $n\ge2$, every integer word length $w\ge\lceil\log_2(n+1)\rceil$, and every list $x_1,\ldots,x_n\in\{0,\ldots,2^w-1\}$, the algorithm outputs the list in nondecreasing order with expected running time at most $Cn$?
--
--   The input occupies n words, with one unsigned w-bit key per word; repeated keys are allowed. The output must contain exactly the input multiset in nondecreasing numerical order, with no stability requirement. The machine is sequential and has w-bit data registers and random-access memory. Unit-cost operations are reads and writes, comparisons, branches, addition and subtraction modulo 2ʷ, multiplication of two words with the product returned in two words, quotient and remainder of two words with a nonzero divisor, bitwise Boolean operations, and left or right shifts by a word-specified amount. Shifted-out bits are discarded, and shifts by at least w return zero. Addresses may use a constant number of words to index polynomially many memory cells; all address computation is charged. An operation can generate one fresh independent uniform w-bit random word. These are the only primitive operations; arbitrary-length arithmetic, a built-in sorting operation and free tables are unavailable. All preprocessing, memory initialization performed by the algorithm, and output writes count. A fixed finite program receives n and w; it may select methods according to their values but has no advice depending on them. Las Vegas means every terminating computation is correct and the algorithm terminates with probability one. Expectation is over the internal random choices for each fixed input. C must be independent of both n and w, including when w grows with n.
--
--   Prove the existence of a single uniform, always-correct Las Vegas program whose expected running time is at most Cn on every admissible (n,w,input), for one C independent of n and w. A negative answer must show that every such sorting program has unbounded expected-time/n ratio over these inputs. A lower bound only for comparison sorting, deterministic programs, or a different word instruction set does not establish that negation.
-- source:
--   TCS-6537, Expected linear-time integer sorting for every word length, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6537. Yijie Han; Mikkel Thorup Integer sorting in \(O(n\sqrt{\log  \log  n})\) expected time and linear space, FOCS 2002, 135–144; result and word-length dependence also summarized in the introduction of the author-hosted SWAT 2014 paper https://doi.org/10.1109/SFCS.2002.1181890. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean (AtlasA.RAM.TCS6537).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS6537 :
    AtlasA.RAM.TCS6537 := by sorry
