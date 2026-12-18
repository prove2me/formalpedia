-- Prove2me | Theorems.hex_6c.hex_c5.Thm_NudgeCongestion_theorem_3_1
-- name    : NudgeCongestion.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:30.426417+00:00
-- url     : https://prove2.me/theorems/6cc55b98-2405-5a4b-8486-cbe6fd2ec115
-- title:
--   Theorem 3.1 — the approach approximately maximizes expected matches
-- statement:
--   Suppose Assumptions 1 and 2, the latter for the expectation oracle $O$ of Definition 2 with threshold $L$ and for $\mathrm{CNA}(C)$ built from an increasing, strictly discretely concave $u \ge 0$ and a fixed tie-break. Then NudgeCapComputation$(O, \bar c)$ with $\bar c_j = \sum_i Z_{ij}$ returns some $C^*$, the allocation $X^* = \mathrm{CNA}(C^*)$ is safe, and
--   $$\mathbb E[\mathrm{Matches}_Z(X^*)] \ge L \cdot \max_{C' \text{ safe},\ X \text{ feasible for } Z, C'} \mathbb E[\mathrm{Matches}_Z(X)],$$
--   where the maximum ranges over all safe $C' \in \mathbb N^P$ and is attained.
--
--   Differences from the source:
--   - encoding: capacity vectors C ∈ ℕ^P and binary matrices Z, X → C : J → ℕ read only at programs of P; Z, X as finite sets of their 1-entries (pairs (i, j)); reason: every definition ignores coordinates outside P and X ⊆ Z forces zero load there, so the instances coincide
--   - generalization: the match μ_X = M(f(X)) is deferred acceptance on the post-nudge lists → any random outcome (adoption, ranked lists, match) whose match puts each student at most once and only on a program of their own list; reason: the paper's proofs use only these properties; deferred acceptance satisfies them, so the source statement is the special case
--   - encoding: expectations over random adoption, application and match → the law of the outcome under each allocation is a probability mass function on a countable outcome type; E[f] = ∑' ω P(ω) f(ω) for bounded counts f; reason: the outcome type (adoption bits, finite lists, match) is countable, so every distribution on it is discrete; the counts are bounded by |S|, so the sums converge
--   - reading: Assumption 1: an applicant with k nudges adopts by adding one nudged program to the top of the list with probability q(k); applicants do not apply to desirable matches without adopting → P(i adopts) = q(k_i(X)); an adopter's list has a program j with X_ij = 1 at its head; a non-adopter's list contains no j with Z_ij = 1 (nothing else is constrained); reason: the weakest reading of the assumption that the proof of Theorem 3.2 uses; stronger readings are special cases
--   - reading: Definition 2: O_j(X) = 1 iff the expected number of High likelihood and nudged applicants admitted is at least L times the expected number that effectively applies → O_j(X) = 1 iff E[#High applicants of j functionally applying and matched to j] ≥ L·E[#High applicants functionally applying to j] and the same for the students with X_ij = 1, products not ratios; reason: Definition 1's ℓ_j is the minimum of the High and nudged acceptance rates; multiplying out makes footnote 4's 'rate 1 with no applicants' automatic
--   - generalization: Assumption 2: O_j(0) = 1 for all j, and the monotonicity conditions for all programs k ≠ j → O_j(∅) = 1 and both monotonicity conditions required only for programs j, k ∈ P; reason: safety and Algorithm 1 involve only programs of P; the paper's assumption implies this weaker one
--   - reading: CNA(C): the allocation returned with an increasing, strictly discretely concave u : ℕ → ℝ≥0, ties broken by a fixed ordering over allocations → CNA Z C u tb for any u with u ≥ 0, Monotone u, strictly decreasing increments, and any injective rank tb on allocations (first optimum in rank order); reason: the paper fixes one such u and ordering and its results hold for each; the theorem quantifies over all of them
--   - reading: C(t)_j ← largest c ∈ [0, C(t−1)_j] with O_j(CNA(C(t−1)_{−j}, c)) = 1, 'which can be done via binary search' → C(t)_j is the output of an upper-midpoint binary search on [0, C(t−1)_j] that never queries 0; every query is one oracle call; reason: the paper names binary search as the method; under Assumption 2 the predicate is non-increasing and true at 0, so the search returns the largest feasible c
--   - encoding: C* is returned by NudgeCapComputation(O, c̄) → ∃ T, T is the first round ≥ 1 with C(T) = C(T−1), and C* = C(T); reason: termination is part of the conclusion, not a hypothesis
-- source:
--   arXiv:2610.08275v1, Theorem 3.1, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_c1.hex_91.Def_NudgeCongestion_CNA
import Definitions.hex_52.hex_36.Def_NudgeCongestion_MatchModel
import Definitions.hex_fe.hex_b6.Def_NudgeCongestion_NudgeCapComputation

namespace NudgeCongestion

/-- Theorem 3.1 (arXiv:2610.08275v1, p. 9).  Under Assumptions 1 and 2 (the latter for the
expectation oracle of Definition 2), NudgeCapComputation(O, c̄) returns some `C*` (at the first
round `T` with `C^{(T)} = C^{(T-1)}`), `X* = CNA(C*)` is safe, and
`E[Matches_Z(X*)] ≥ L · max {E[Matches_Z(X)] : C' safe, X feasible for Z, C'}`, the maximum
being attained. -/
theorem theorem_3_1 {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] [DecidableEq J]
    (Z : Finset (S × J)) (u : ℕ → ℝ) (tb : TieBreak S J) (q : ℕ → ℝ)
    (M : MatchModel S J) (L : ℝ)
    (hu : IsCNAUtility u) (hA1 : Assumption1 Z q M)
    (hA2 : Assumption2 Z u tb (expectationOracle M L)) :
    ∃ T : ℕ, IsStopRound Z u tb (expectationOracle M L) (cbar Z) T ∧
      IsSafeAlloc Z (expectationOracle M L)
        (CNA Z (capIter Z u tb (expectationOracle M L) (cbar Z) T) u tb) ∧
      ∃ m : ℝ,
        IsGreatest {v : ℝ | ∃ (C' : J → ℕ) (X : Finset (S × J)),
          IsSafeCap Z u tb (expectationOracle M L) C' ∧ IsFeasible Z C' X ∧
          v = expectedMatches M Z X} m ∧
        L * m ≤ expectedMatches M Z
          (CNA Z (capIter Z u tb (expectationOracle M L) (cbar Z) T) u tb) := by sorry

end NudgeCongestion
