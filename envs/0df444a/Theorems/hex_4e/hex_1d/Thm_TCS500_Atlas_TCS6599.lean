-- Prove2me | Theorems.hex_4e.hex_1d.Thm_TCS500_Atlas_TCS6599
-- name    : TCS500.Atlas.TCS6599
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:40.510485+00:00
-- url     : https://prove2.me/theorems/4e1d9d8c-ace6-5994-a464-8004c958cb41
-- title:
--   Hitting Set conjecture (TCS-6599)
-- statement:
--   Is the randomized Hitting Set conjecture true? For every $\varepsilon\in(0,1)$, does there exist an integer $c\ge1$ such that no uniform bounded-error randomized word-RAM algorithm decides the following problem in worst-case time $O(n^{2-\varepsilon})$? The input is two lists $A,B$, each of $n$ subsets of $[d]$, where $n\ge2$ and $d=\lceil c\log_2 n\rceil$. Decide whether
--
--
--   $$
--   \exists a\in A\ \forall b\in B:\quad a\cap b\ne\varnothing.
--   $$
--
--
--   The chosen set must be one of the supplied sets in $A$. This is the source's fine-grained two-list problem, not the general optimization problem of selecting a small hitting set from the universe.
--
--   Write $[d]=\{1,\ldots,d\}$. Sets are supplied explicitly as $d$-bit incidence vectors; lists may contain repetitions and empty sets. Equivalently, the answer is yes if some vector $a\in A$ has integer inner product $\sum_{j=1}^d a_j b_j>0$ with every $b\in B$. The coordinate sum is over integers, not modulo two. The dimension constant $c$ is fixed independently of input size.
--
--   Use a word RAM with word length
--
--
--   $$
--
--   w=\max\!\left\{\lceil4\log_2(n+2)\rceil,\ \lceil\log_2(2nd+n+d+8)\rceil\right\}.
--
--   $$
--
--
--   The second term ensures that the full explicit input and its headers fit in the address universe even for small $n$ and a large fixed dimension constant $c$. For every fixed $c$, it is eventually dominated by the first term, so this finite-input correction leaves the stated asymptotic time hypothesis unchanged. Incidence vectors are packed into consecutive words, with unused bits zero. A machine has a finite program independent of $n$, word-addressed memory, and unit-cost word reads/writes, copies, comparisons, branches, arithmetic addition/subtraction/multiplication modulo $2^w$, quotient and remainder for a nonzero divisor, bitwise Boolean operations and shifts. Shifts by at least $w$ return zero; division by zero may return zero. A uniformly random independent $w$-bit word is available at unit cost. Memory initially contains only the instance; any further preprocessing or lookup-table construction is charged. There are no oracles, advice or unit-cost operations on arbitrarily long integers.
--
--   A bounded-error algorithm must output the correct yes/no answer with probability at least $2/3$ on every valid input. Its runtime bound applies to every random tape and every input, not only in expectation. For fixed $\varepsilon,c$, a forbidden algorithm would have constants $K,n_0$ such that it takes at most $Kn^{2-\varepsilon}$ instructions for every $n\ge n_0$; the constants and program may depend on $c,\varepsilon$. Finite smaller instances must also be decided correctly within finite time.
--
--   The order $\forall\varepsilon\,\exists c$ is essential. Refutation requires one $\varepsilon>0$ such that for every fixed $c$ there is an algorithm with that same exponent saving; it does not require the same program or multiplicative constant for all $c$. Conversely, a faster algorithm at one small dimension constant does not refute the conjecture. Choosing integral $c$ is harmless because extra zero coordinates pad smaller dimensions.
--
--   Give a complete mathematically correct Lean-checked proof of the conjecture or its negation in the stated bounded-error word-RAM model. A refutation must supply a common positive exponent saving across all fixed dimension constants. A proof conditional on another unproved hypothesis is not a proof of this conjecture. A lower bound only for deterministic algorithms, a restricted instruction set, or an isolated value of $c$ does not suffice.
-- source:
--   TCS-6599, Hitting Set conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6599. Haozhe An; Mohit Gurumukhani; Russell Impagliazzo; Michael Jaber; Marvin Künnemann; Maria Paula Parga Nina The Fine-Grained Complexity of Multi-Dimensional Ordering Properties, Theorem 11 and its proof formulate Hitting Set as an existential/universal nonorthogonality problem in dimension c log n. https://doi.org/10.4230/LIPIcs.IPEC.2021.3. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Word.lean (Atlas500.GroupC.WordRAM.TCS6599).

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

theorem TCS500.Atlas.TCS6599 :
    Atlas500.GroupC.WordRAM.TCS6599 := by sorry
