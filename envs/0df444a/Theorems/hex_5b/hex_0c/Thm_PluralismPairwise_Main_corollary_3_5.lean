-- Prove2me | Theorems.hex_5b.hex_0c.Thm_PluralismPairwise_Main_corollary_3_5
-- name    : PluralismPairwise.Main.corollary_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:11.242633+00:00
-- url     : https://prove2.me/theorems/5b0cada5-8a86-529f-b5fb-bb3426a2ac71
-- title:
--   Corollary 3.5 — non-identification of an inseparable weight (corrected: weight-one boundary)
-- statement:
--   Let $j$ be a perfectly inseparable priority in a valid finite model, and suppose either $\omega_j<1$, or $\omega_j=1$ and some simplex weighting of the same utilities with zero weight on $j$ has zero decisiveness at every query. Then for every link function and every $\gamma\in[0,1)$ there is a valid model with the same utilities, weight $\gamma$ on $j$, and uniformly scale-free indistinguishable zero-threshold behavior.
--
--   Differences from the source:
--   - correction: the source allows every weight $\omega_j$ → Lean requires $\omega_j<1$, or at $\omega_j=1$ a zero-decisiveness simplex weighting of the other priorities; reason: at $\omega_j=1$ the source model has zero decisiveness everywhere, so a model with $\omega'_j=\gamma<1$ is indistinguishable exactly when the other priorities admit such a weighting (counterexample: two priorities, the second perfectly separable with a nonzero gap; and every one-priority model); the added condition excludes exactly these failing cases
--   - correction: the source perfect-inseparability definition includes equal-output queries → Lean uses distinct-output queries; reason: the printed condition is impossible at $y=y'$
--   - reading: scale-free indistinguishability could be read querywise → Lean uses one scale for all queries; reason: the proof rescales all other weights by one common factor
-- source:
--   arXiv:2607.02672v2, Corollary 3.5, p. 19 (PDF 20)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Corollary 3.5, p. 19 (PDF 20), corrected at the weight-one
boundary: either `ω_j < 1`, or (when `ω_j = 1`) the other priorities admit a simplex weighting
with zero decisiveness at every query. Exactly the failing weight-one models are excluded. -/
theorem corollary_3_5 {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (hperm : PermutationInvariant phi) (M : PriorityModel I (Rule X Y))
    (hmodel : IsPriorityModel M) (hnorm : IsNormalized M)
    (j : I) (hinsep : PerfectlyInseparablePriority M j)
    (hweight : M.weight j < 1 ∨
      ∃ M'' : PriorityModel I (Rule X Y), M''.utility = M.utility ∧ IsPriorityModel M'' ∧
        M''.weight j = 0 ∧ ∀ q, decisiveness phi M'' q = 0)
    (h : LinkFunction) :
    ∀ gamma : ℝ, gamma ∈ Set.Ico (0 : ℝ) 1 →
      ∃ M' : PriorityModel I (Rule X Y), M'.utility = M.utility ∧
        IsPriorityModel M' ∧ M'.weight j = gamma ∧
        ScaleFreeIndistinguishable h phi M M' := by sorry

end PluralismPairwise.Main
