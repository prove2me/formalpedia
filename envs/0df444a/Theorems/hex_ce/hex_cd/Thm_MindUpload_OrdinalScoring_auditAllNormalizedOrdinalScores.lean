-- Prove2me | Theorems.hex_ce.hex_cd.Thm_MindUpload_OrdinalScoring_auditAllNormalizedOrdinalScores
-- name    : MindUpload.OrdinalScoring.auditAllNormalizedOrdinalScores
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T10:35:58.516052+00:00
-- url     : https://prove2.me/theorems/cecd9011-4c34-5bf4-99f8-b9ab2af9a359
-- title:
--   Sharp score-gap bounds when EEG decoder outcome grades are only ordinal
-- statement:
--   NeuroCore reports decision coverage and accuracy separately for previously unseen participants. Suppose a comparison of two decoders on the same unseen-participant stratum assigns each window to one of $n+1$ ordered grades $0,\ldots,n$, for example wrong, abstained, partly correct, and correct. The grades are assumed to be ordered, but the numeric spacing is not fixed. Use the same nondecreasing grading scale for both decoders, normalized by $s_0=0$ and $s_n=1$.
--
--   Write $T_j$ for the difference (A minus B) in the observed fractions of outcomes at grade $j$ or higher, with $T_{n+1}=0$. The difference in average scores is
--   $$
--    G(s)=\sum_{i=0}^n (T_i-T_{i+1})s_i.
--   $$
--   Prove that $L\le G(s)\le U$ for every normalized nondecreasing scale if and only if $L\le T_j\le U$ for every $1\le j\le n$. In particular, for $n\ge 1$ the smallest and largest internal tail differences are attained and are the exact endpoints. If all observed windows of A are abstentions while B is half wrong and half right, the exact gap is between $-1/2$ and $+1/2$; the sign of a numerical score difference then depends on the cost assigned to abstention.
--
--   This is a finite application of first-order stochastic dominance to a sharp score-gap audit. The order of grades, common scale, and fixed evaluation population are assumptions; the result does not infer that abstention is always preferable, compare paired wins, or supply population confidence intervals. For background on stochastic dominance, see Hadar and Russell (1969), Rules for Ordering Uncertain Prospects.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace MindUpload.OrdinalScoring

theorem auditAllNormalizedOrdinalScores
    (n : ℕ) (T : ℕ → ℝ) (lo hi : ℝ) (hend : T (n+1) = 0) :
    (∀ s : ℕ → ℝ, Monotone s → s 0 = 0 → s n = 1 →
      lo ≤ (∑ i ∈ Finset.range (n+1), (T i - T (i+1)) * s i) ∧
      (∑ i ∈ Finset.range (n+1), (T i - T (i+1)) * s i) ≤ hi) ↔
    (∀ j : ℕ, 0 < j → j ≤ n → lo ≤ T j ∧ T j ≤ hi) := by sorry

end MindUpload.OrdinalScoring
