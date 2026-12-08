-- Prove2me | Theorems.hex_97.hex_ee.Thm_TCS500_Atlas_TCS7261
-- name    : TCS500.Atlas.TCS7261
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:05.609689+00:00
-- url     : https://prove2.me/theorems/97ee577c-6b09-5dcc-9c21-6ba9bda88abb
-- title:
--   Linear-time minimization of deterministic finite automata (TCS-7261)
-- statement:
--   For every fixed alphabet size $a\ge2$, is deterministic minimization of complete finite automata over $[a]=\{0,\ldots,a-1\}$ possible in $O(n)$ worst-case time on the word-RAM defined below? More explicitly, the target is
--
--   $$
--   \forall a\ge2\ \exists M_a,C_a,n_a\ \forall n\ge n_a\ \forall A\text{ with }n\text{ states},\quad M_a(A)\text{ outputs a smallest equivalent complete DFA in at most }C_a n\text{ steps}.
--   $$
--
--    Here $M_a$ is a single finite program independent of $n$; $C_a$ and $n_a$ may depend on $a$, and $n_a\ge a$ may be assumed. The task is exact language-preserving minimization, with no prescribed canonical naming of output states.
--
--   For $n\ge1$, an input DFA is $A=([n],[a],\delta,s,F)$, where $\delta:[n]\times[a]\to[n]$ is total, $s\in[n]$, and $F\subseteq[n]$. Its explicit input consists of $n$, $s$, the $an$ transition targets, and $n$ accepting-state bits, one target or bit per input word. Extend $\delta$ to finite words by $\delta^*(q,\varepsilon)=q$ and $\delta^*(q,ub)=\delta(\delta^*(q,u),b)$. The recognized language is $\{u:\delta^*(s,u)\in F\}$. The output is an explicit complete DFA $B=([k],[a],\delta',s',F')$, $1\le k\le n$, recognizing exactly that language, with $k$ minimal among all complete DFAs over the same alphabet. Unreachable input states may be discarded; no equivalence partition for them is required. Both input and output transitions are explicitly represented.
--
--   Use one sequential deterministic word-RAM with word length $w=\lceil2\log_2(n+2)\rceil$, addressed word memory and finitely many registers. Reading or writing one addressed word, addition, subtraction and multiplication modulo $2^w$, Boolean bit operations, shifts by an amount less than $w$, comparisons and conditional branches each cost one step. No arbitrary-precision arithmetic, oracle instruction or externally supplied lookup table is available. The finite program may depend on the fixed alphabet size but not on the input size. All algorithmic preprocessing, auxiliary-table construction, initialization and output writing are charged to the running time; memory beyond the input has a fixed blank initial value. The asymptotic target is considered for $n\ge n_a\ge a$, so the explicit $an$-word transition table fits the chosen word address space. Finitely many smaller sizes for each fixed alphabet are finite exceptions to the asymptotic claim. This spells out the input-addressing convention without changing the saved logarithmic word formula. The cost is in word operations, not bit operations: the input uses $\Theta(n)$ words for fixed $a$. There is no randomization, expected-time qualification, distribution on inputs, language approximation or promise on the transition graph.
--
--   Provide a complete Lean-checked proof of the displayed proposition or its logical negation, including correctness, minimality, explicit output and the stated RAM cost. A positive proof must cover every fixed $a\ge2$ by a uniform-in-$n$ finite program and fixed constants. A negative proof must establish that for some fixed $a\ge2$, every correct program in this full RAM model fails an $O(n)$ worst-case bound: no constants $C,n_0$ work for all sufficiently large inputs. A lower bound restricted to partition refinement, a comparison model or one particular minimization algorithm does not prove this negation. A conditional lower bound establishes only its conditional version.
-- source:
--   TCS-7261, Linear-time minimization of deterministic finite automata, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7261. Loris D’Antoni; Margus Veanes Minimization of Symbolic Automata, Introduction and classical DFA minimization comparison; the word-RAM target is an explicit editorial model convention. https://cseweb.ucsd.edu/~ldantoni/papers/popl14.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean (AtlasA.RAM.TCS7261).

import Definitions.hex_2f.hex_55.Def_TCS500_A_Network

theorem TCS500.Atlas.TCS7261 :
    AtlasA.RAM.TCS7261 := by sorry
