-- Prove2me | Theorems.hex_8d.hex_f5.Thm_OrderTrotter_lemma_8
-- name    : OrderTrotter.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:17.888509+00:00
-- url     : https://prove2.me/theorems/8df55857-3397-5da1-b386-d30a1c104c3b
-- title:
--   Lemma 8: the minimum depth of a single stage of $S^{(p)}_c$ is $1$ plus the longest all-0 or all-1 substring of $c$
-- statement:
--   For $n\ge1$ and $\pi\in S_n$ with $c=c(\pi)$, the minimum circuit depth of a single stage $\prod_{j=1}^ne^{-iH_{\pi(j)}\delta}$ of $S^{(p)}_c$ is
--   $$\mathrm{depth}(c)=1+\max_{1\le j\le l\le n-1}\{l-j+1:c_j=c_{j+1}=\dots=c_l\}$$
--   (the maximum of the empty set being $0$). Here a circuit of depth $d$ assigns each gate a layer in $\{1,\dots,d\}$ so that gates sharing a qubit (terms $k,k+1$) are in different layers ordered as in the stage; gates on terms $|a-b|\ge2$ act on disjoint qubits.
--
--   Differences from the source:
--   - reading: 'minimum circuit depth of a single stage' (no definition in the paper) → least d such that a layering λ : {1..n} → {1..d} exists with λ(k) < λ(k+1) iff k precedes k+1 in the stage, for 1 ≤ k ≤ n − 1; reason: standard depth of a circuit of 2-qubit gates: only gates sharing a qubit are ordered
--   - encoding: patterns c ∈ {0,1}^{n−1} labelling S_c (Definition 7) → permutations π ∈ S_n with c = c(π) (pattern π : ℕ → Bool, 1-based, false outside 1..n−1); reason: every c is c(π) for some π; avoids depending on the well-definedness of S_c
--   - encoding: a chain of n local terms (n ≥ 1 implicit; the stage has n gates and c ∈ {0,1}^{n−1}) → hypothesis 1 ≤ n; reason: at n = 0 there is no stage and no pattern c, so the excluded case is undefined in the source (with no gates the Lean depth would be 0)
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 8, p. 15

import Mathlib
import Definitions.hex_2e.hex_65.Def_OrderTrotter_Pattern
import Definitions.hex_5c.hex_74.Def_OrderTrotter_Depth

set_option autoImplicit false

namespace OrderTrotter

/-- Lemma 8 (arXiv:2610.03672v1, p. 15, Eq. (78)). For `n ≥ 1` and `π ∈ S_n`, the minimum
circuit depth of a single stage `∏_{j=1}^{n} e^{−iH_{π(j)}δ}` of the product formula `S^{(p)}_c`,
`c = c(π)`, is `1` plus the length of the longest all-0 or all-1 substring of `c`:
`depth(c) = 1 + max_{1≤j≤l≤n−1} {l − j + 1 : c_j = c_{j+1} = ⋯ = c_l}` (the maximum of the empty
set being `0`). -/
theorem lemma_8 (n : ℕ) (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    stageDepth π = 1 + longestRun n (pattern π) := by sorry

end OrderTrotter
