-- Prove2me | Theorems.hex_87.hex_9f.Thm_TCS500_Atlas_TCS6600
-- name    : TCS500.Atlas.TCS6600
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:49.095282+00:00
-- url     : https://prove2.me/theorems/879f5b99-54a5-5c50-80a5-a3e8216de052
-- title:
--   Optimal explicit pseudorandom generators for read-once branching programs (TCS-6600)
-- statement:
--   Does there exist one deterministic finite-program algorithm $A$ and absolute integers $C,D\ge1$ with the following property? For every $n,w\ge2$ and $p\ge1$, all integers, the algorithm specifies an integer seed length $s=s(n,w,p)\ge0$ and a function
--
--
--   $$
--   G_{n,w,p}:\{0,1\}^{s}\longrightarrow\{0,1\}^{n}
--   $$
--
--
--   with $s\le Cq$, where $q=\lceil\log _2 n\rceil+\lceil\log _2 w\rceil+p$, such that every length-$n$, width-at-most-$w$ ordered binary read-once branching program $B$ satisfies
--
--
--   $$
--   \left|\Pr_{u\sim U_s}[B(G_{n,w,p}(u))=1]-\Pr_{z\sim U_n}[B(z)=1]\right|\le 2^{-p}?
--   $$
--
--
--   Here $U_k$ is the uniform distribution on the $2^k$ binary strings of length $k$. Require $A$ to compute both $s(n,w,p)$ and any requested bit $G_{n,w,p}(u)_i$, $1\le i\le n$, in at most $Dq$ work bits and $(nw2^p)^D$ steps per call, in the model below. The same algorithm, constants and generator family must work for every parameter triple and every permitted program.
--
--   A length-$n$, width-at-most-$w$ ordered binary read-once branching program consists of nonempty finite layers $V_0,\ldots,V_n$, each of size at most $w$, a start state in $V_0$, an accepting subset of $V_n$, and functions $\delta_{i,b}:V_{i-1}\to V_i$ for $1\le i\le n$, $b\in\{0,1\}$. On input $z$, the state is updated by $\delta_{i,z_i}$ at step $i$; $B(z)=1$ exactly when the final state is accepting. The bit order is $z_1,\ldots,z_n$. Transitions may merge states, including two equally labeled edges from distinct states; no regularity or permutation promise is imposed. The transition tables, start state and accepting subset are arbitrary finite, possibly nonuniform data. The generator receives none of them.
--
--   The algorithm is a deterministic multitape Turing machine with a fixed finite program and a mode flag. In the seed-length mode its input is $(n,w,p)$ and its output is $s(n,w,p)$ in binary. In the bit mode its input is $(n,w,p,u,i)$ and it outputs exactly one bit before halting. Integer parameters use canonical binary notation with separators; the seed is its full binary string, with leading zeroes retained. Inputs occupy read-only tapes whose heads are bounded by endmarkers. There is a fixed finite number of initially blank, semi-infinite work tapes over $\{0,1,\square\}$, with heads moving by at most one cell per transition. Each distinct work-tape cell visited is charged two work bits, including blank cells. This fixed encoding of tape symbols only fixes a constant in the space bound. All counters, arithmetic, stored history and preprocessing are charged; output is write-only and cannot serve as storage. There is no advice, oracle, external clock or other uncounted memory. Each transition costs one time step. The required bounds hold on every valid call, for every seed and requested index. Only the requested bit must be output in bit mode; there is no requirement to store the whole length-$n$ string.
--
--   Probabilities are exact uniform finite averages. In particular, a seed always has weight $2^{-s}$, even if several seeds produce the same string; signed weights and externally assigned coefficients are not permitted. The parameter $p$ controls additive error, not failure probability of a randomized construction: $A$ itself is deterministic. With $\varepsilon=2^{-p}$, the target is $O(\log n+\log w+\log(1/\varepsilon))$ seed length and work space. Ceiling conventions change only constants. Arbitrary $0<\varepsilon<1$ can be covered by a dyadic tolerance no larger than $\varepsilon$. No compression requirement $s<n$ is imposed in parameter regimes where the displayed allowance is already at least $n$.
--
--   The six read-only fields are the mode, $n,w,p$, the seed, and the requested position. Each field has its own bounded endmarked tape, so boundaries separate fields. In length mode the seed and position tapes are empty. In bit mode positions are numbered from one.
--
--   Supply a complete mathematically correct proof checked in Lean of the existential proposition above or its full logical negation. An affirmative proof must specify a single finite program and universal constants, formalize its seed-length and bit computations, establish the stated worst-case resource bounds, and prove the additive-error inequality for every permitted program and every parameter triple. A negative proof must rule out every such uniform program and choice of constants; a limitation of one construction, one analysis or one restricted generator class is insufficient. The theorem must use the stated ordinary uniform-seed distribution and arbitrary merging transitions. A result solely for weighted generators, hitting sets or a restricted branching-program subclass does not meet this target.
-- source:
--   TCS-6600, Optimal explicit pseudorandom generators for read-once branching programs, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6600. Noam Nisan Pseudorandom generators for space-bounded computation, Combinatorica 12(4):449–461, DOI 10.1007/BF01305237. Historical reference retained; this pass could not retrieve the original PDF because of TLS/HTTP errors. The bound and attribution are checked in Hoza 2021 and the September 2026 Chen et al. proceedings introduction https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2013W/Nisan_PRG.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Derandomization.lean (Atlas500.GroupC.TCS6600).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

theorem TCS500.Atlas.TCS6600 :
    Atlas500.GroupC.TCS6600 := by sorry
