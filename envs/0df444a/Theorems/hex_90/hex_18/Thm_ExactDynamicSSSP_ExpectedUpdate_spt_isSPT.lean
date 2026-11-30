-- Prove2me | Theorems.hex_90.hex_18.Thm_ExactDynamicSSSP_ExpectedUpdate_spt_isSPT
-- name    : ExactDynamicSSSP.ExpectedUpdate.spt_isSPT
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:45.043003+00:00
-- url     : https://prove2.me/theorems/90180c59-5d04-52aa-b49a-10c9133bd2d7
-- title:
--   The initialization computes a shortest-path tree
-- statement:
--   Let $G$ be a weighted digraph on $\{0,\dots,n-1\}$ with nonnegative real weights and let $s$ be a source. Run the initialization of the data structure on $G$: Dijkstra's algorithm with a Fibonacci-heap queue, recording for every vertex a certified parent. Let $T_{\mathrm{init}}(G,s)$ denote the resulting parent function.
--
--   **Claim.**
--
--   1. $T_{\mathrm{init}}(G,s)$ is a shortest-path tree of $G$ rooted at $s$. That is, $s$ has no parent, and a vertex has no parent exactly when it is $s$ or unreachable from $s$. Every parent arc $\pi(x)\to x$ is present and tight, $d(s,x)=d(s,\pi(x))+w(\pi(x),x)$. Every reachable vertex's parent chain reaches $s$.
--   2. The initialized state is a reachable state of the data structure for the graph $G$: it is obtained from an initialization followed by a (here empty) sequence of updates, and its stored graph is $G$.
--
--   This is the basic correctness of the initialization. It identifies the hop counts $H_x$ of §6, defined as depths in $T_{\mathrm{init}}$, with depths in a genuine shortest-path tree.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §3.5 and §5 (initialization by Dijkstra's algorithm with a Fibonacci heap), §6.1 p. 8 (the certified tree whose depths are $H_x$)

import Mathlib
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- The initialization computes exact labels and a shortest-path tree of the graph it is run
on: its parent function `spt G s` is a shortest-path tree of `G` rooted at `s`, and the
initialized state is a reachable state for `G`. -/
theorem spt_isSPT {n : ℕ} (G : WDigraph n) (s : Fin n) :
    IsSPT G s (spt G s) ∧ IsReachableState G s (initDS G s).ds := by
  sorry

end ExactDynamicSSSP.ExpectedUpdate
