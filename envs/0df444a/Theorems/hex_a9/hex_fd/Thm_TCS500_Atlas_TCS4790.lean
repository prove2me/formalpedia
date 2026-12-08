-- Prove2me | Theorems.hex_a9.hex_fd.Thm_TCS500_Atlas_TCS4790
-- name    : TCS500.Atlas.TCS4790
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:00.546482+00:00
-- url     : https://prove2.me/theorems/a9fdf43f-f6dc-59f9-9823-54fc11a7b514
-- title:
--   Subset Sum below the meet-in-the-middle exponent (TCS-4790)
-- statement:
--   Do there exist constants $\varepsilon\in(0,1/2)$, $c\ge1$ and a uniform classical bounded-error randomized algorithm deciding whether a subset of $n$ positive integers sums to a nonnegative integer target in $O(2^{(1/2-\varepsilon)n}N^{c})$ worst-case time, where $N$ is the total binary input length?
--
--   The input is $n\ge1$, a target $t\ge0$, and an explicitly listed multiset $x_{1},\ldots,x_{n}$ of positive integers, all in binary with delimiters; $N$ is the bit length of that full encoding. Accept if and only if there is $I\subseteq[n]$ with $\sum_{i\in I}x_{i}=t$. Each index is used at most once, repetitions of values are permitted, and the empty subset is allowed. Use a uniform random-access machine with $w=d(n+\lceil\log_{2}(N+2)\rceil)$-bit words for fixed $d\ge1$, large enough to address exponential memory. Unit-cost instructions are word read/write, copy, addition, subtraction and multiplication modulo $2^{w}$, integer quotient and remainder with nonzero divisor, comparisons, Boolean operations and shifts; shifts by at least $w$ return zero. Multiword integers are handled through charged component operations. Input packing, preprocessing and memory initialization are charged. Random words are independent and uniform and cost one instruction each. A fixed finite program receives no advice or tables. It answers correctly with probability at least $2/3$ on every input and the time bound holds on every random execution. Constants are independent of all input values and $n,N$. Quantum operations and random-instance promises are absent.
--
--   For the input convention, write each nonnegative integer z as a unary length header, a zero delimiter and its ordinary most-significant-bit-first binary expansion (zero uses the single digit 0). Concatenate the fields n, t and the n input values. Initially the read-only input array contains one binary digit per cell, starting at address zero, and register zero holds N. The program may pack these digits using charged instructions.
--
--   Give a complete Lean-checked proof that one uniform classical randomized algorithm, constants $0<\varepsilon<1/2$, $c\ge1$, and a constant multiplier meet the stated $2^{(1/2-\varepsilon)n}N^c$ time bound on every random execution and success probability at least $2/3$ on every input, or prove in Lean that no such choices exist. The theorem must allow unrestricted binary magnitudes, repeated positive values, all targets, and the full permitted RAM model.
-- source:
--   TCS-4790, Subset Sum below the meet-in-the-middle exponent, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4790. Alexander Helm; Alexander May Subset Sum Quantumly in \(1.17^{n}\), PDF page 2: explicit classical worst-case question. https://doi.org/10.4230/LIPIcs.TQC.2018.5. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean (AtlasA.RAM.TCS4790).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS4790 :
    AtlasA.RAM.TCS4790 := by sorry
