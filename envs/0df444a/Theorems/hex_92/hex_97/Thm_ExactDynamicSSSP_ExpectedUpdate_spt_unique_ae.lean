-- Prove2me | Theorems.hex_92.hex_97.Thm_ExactDynamicSSSP_ExpectedUpdate_spt_unique_ae
-- name    : ExactDynamicSSSP.ExpectedUpdate.spt_unique_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:38:23.073552+00:00
-- url     : https://prove2.me/theorems/9297e57a-73cb-579b-b5b7-0cb1135a94b5
-- title:
--   Almost surely the shortest-path tree is unique
-- statement:
--   Let $G$ be drawn from $\mathcal G_{n,j}$ (a uniformly random set of $j$ arcs among the $n(n-1)$ ordered pairs of distinct vertices) with independent $U[0,C)$ weights, $C>0$, and fix a source $s$.
--
--   **Claim.** Almost surely, every shortest-path tree of $G$ rooted at $s$ coincides with the tree $T_{\mathrm{init}}$ computed by the initialization: if $\pi$ is a parent function such that $\pi(s)$ is null, $\pi(x)$ is null exactly for $x=s$ and for unreachable $x$, each parent arc $\pi(x)\to x$ is present and tight ($d(s,x)=d(s,\pi(x))+w(\pi(x),x)$), and every reachable vertex's parent chain reaches $s$, then
--
--   $$\pi=T_{\mathrm{init}}.$$
--
--   With continuous independent weights, distinct simple paths have distinct weights and all weights are positive almost surely, so each reachable vertex has a unique shortest path. Consequently the parent function maintained by the dynamic data structure, which is always a shortest-path tree, agrees almost surely with the tree whose depths define $H_x$ in §6.
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, §6.1 (p. 8): with continuous i.i.d. weights shortest paths are almost surely unique, so the certified tree is the shortest-path tree

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Almost surely under `𝒢_{n,j}` with independent `U[0,C)` weights, the shortest-path tree
from `s` is unique: every shortest-path tree of the sample's graph coincides with the tree
`spt` computed by the initialization. -/
theorem spt_unique_ae {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j : ℕ) :
    ∀ᵐ g ∂(gnm n C j), ∀ par : Fin n → Option (Fin n),
      IsSPT g.graph s par → par = spt g.graph s := by sorry

end ExactDynamicSSSP.ExpectedUpdate
