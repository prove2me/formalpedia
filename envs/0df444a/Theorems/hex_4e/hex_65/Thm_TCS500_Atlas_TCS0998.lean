-- Prove2me | Theorems.hex_4e.hex_65.Thm_TCS500_Atlas_TCS0998
-- name    : TCS500.Atlas.TCS0998
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:54.747368+00:00
-- url     : https://prove2.me/theorems/4e654a34-c1a5-5b00-9945-0b31031850e5
-- title:
--   Fast merging of summaries for symmetric streaming computations (TCS-0998)
-- statement:
--   Does every total, order-invariant Boolean stream function computable deterministically in polylogarithmic space and polylogarithmic time per item also admit a deterministic summary scheme with polylogarithmic message size, working space, and time per merge, correct for every binary merge tree? The uniform families, input lengths and costs in this question are specified below.
--
--   For each integer $N\geq2$, let $f_N$ map every nonempty sequence over $[N]=\{1,\ldots,N\}$ of length at most $N$ to one bit. Totality means every such sequence is in its domain. Order invariance means permuting any sequence leaves its value unchanged; it is stronger than merely swapping two players. A streaming algorithm is one fixed deterministic program given $N$ in binary, which starts with an initialized state, reads one item at a time, and produces $f_N(x)$ when the stream ends. There must be constants $B,c$, depending on the family but not $N$, for which initialization, each update and final output take at most $B\log^c(N+2)$ steps, and the stored state and temporary workspace use that many bits. A merge scheme consists of three fixed deterministic programs: a map $\Phi_N$ from one item to a summary, a map $\mu_N$ from two summaries to a summary, and a decoder $\eta_N$ from a summary to a bit. Summaries may include their represented length. For every valid sequence and every rooted binary tree whose leaves are its items in any order, apply $\Phi_N$ at the leaves, $\mu_N$ at internal nodes and $\eta_N$ at the root. The resulting bit must equal $f_N(x)$. Intermediate summaries may depend on the tree; only the decoded answer must be invariant. Each message, workspace and invocation time is bounded by $B_1\log^{c_1}(N+2)$, for constants depending on the family. Time means steps of a standard deterministic multitape Turing machine on binary representations; input and output tapes have the usual sequential access. The programs receive $N$ and their local arguments, with no advice or precomputed data depending on $N$. Both models are exact and deterministic. The conclusion is existence of a merge scheme for each streaming-computable family, not a promised efficient compiler from arbitrary program descriptions.
--
--   Give a complete Lean-checked proof of the universal simulation, including the time, memory and arbitrary-tree guarantees. Alternatively give a total symmetric family with a qualifying streaming algorithm and prove that no qualifying merge scheme exists. A slow merge procedure with short messages, a separation using a promise, or a private-randomness separation does not decide this specified question.
-- source:
--   TCS-0998, Fast merging of summaries for symmetric streaming computations, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0998. D. Sivakumar Sublinear.info, Problem 19: broad comparison; final sentence is grammatically incomplete. https://sublinear.info/index.php?title=Open_Problems:19. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Streams.lean (AtlasA.Stream.TCS0998).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS0998 :
    AtlasA.Stream.TCS0998 := by sorry
