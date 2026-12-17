-- Prove2me | Theorems.hex_72.hex_30.Thm_Sublemma_MO_mo_81423
-- name    : Sublemma.MO.mo_81423
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:00.827178+00:00
-- url     : https://prove2.me/theorems/7230331b-262a-5984-a805-a631a2ccb168
-- title:
--   Secretary problem extensions (MathOverflow 81423)
-- statement:
--   # Secretary problem extensions (MathOverflow 81423)
--
--   Source: https://mathoverflow.net/questions/81423 (asked by Jean-Pierre, 2011).
--
--   Rules of the classical secretary problem, kept in all three variants. There are `n` candidates,
--   strictly ranked from the best to the worst, and `n` is known. They arrive one at a time in
--   uniformly random order. When a candidate arrives we only learn how she compares with the
--   candidates seen so far (relative ranks, never absolute ranks). Each candidate is accepted or
--   rejected on arrival, and a rejected candidate cannot be recalled.
--
--   The question asks for the optimal strategy and its probability of success when the aim is:
--
--   1. to choose the very best or the worst candidate (one selection);
--   2. to choose the median candidate (one selection);
--   3. to choose the very best and the worst candidates (two selections).
--
--   `main` states the answers.
--
--   1. For every `n ≥ 1` the optimal probability is `(m + 1) / (2 m + 1)` when `n = 2 m + 1` or
--      `n = 2 m + 2`, that is `(n + 1) / (2 n)` for odd `n` and `n / (2 (n - 1))` for even `n`. It is
--      attained by the rule: reject the first `⌊n / 2⌋` candidates, then accept the first candidate
--      who is better than all earlier ones or worse than all earlier ones. (L. Bayón, P. Fortuny
--      Ayuso, J. M. Grau, A. M. Oller-Marcén, M. M. Ruiz, The Best-or-Worst and the Postdoc problems,
--      J. Comb. Optim. 35 (2018), Theorems 1 and 2; arXiv:1706.07185.)
--   2. The median candidate exists when `n` is odd. The optimal probability of choosing her tends
--      to `0` as `n → ∞`. (J. S. Rose, Selection of nonextremal candidates from a random sequence,
--      J. Optim. Theory Appl. 38 (1982), 207-219, as reported by Goldenshluger, Malinovsky and
--      Zeevi, arXiv:1901.04183, Section 2. For finite `n` the optimal rule and its probability are
--      computed by backward induction; no closed form is stated here.)
--   3. The optimal probability of choosing both the best and the worst tends to `e⁻²` as `n → ∞`.
--      No published source was found for this variant. The value `e⁻²` is the limit given by the
--      exact backward induction (computed for `n ≤ 3200`) and by its continuous approximation; the
--      optimal rule takes the first candidate who is better or worse than all earlier ones from
--      about position `n / e` on, then the first opposite extreme from about position `n / e` on.
--
--   Encoding. An arrival order is a permutation `σ` of `Fin n`: `σ i` is the absolute rank of the
--   `i`-th arrival, `0` being the best and `n - 1` the worst. A uniformly random order is a uniformly
--   random permutation, so a probability is a number of permutations divided by `n !`. A rule `s`
--   answers, for each order `σ` and each arrival `k`, whether arrival `k` is accepted; with `m`
--   selections allowed, the candidates chosen are the first `m` accepted arrivals. The rule is
--   admissible (`Adapted`) when its answer at arrival `k` is the same for any two orders in which
--   arrivals `0, …, k` are in the same relative order: this says exactly that the decision uses only
--   the relative ranks seen so far, and that it is taken on arrival. The optimal probability is the
--   supremum over admissible rules (a maximum, since there are finitely many rules). Randomised
--   rules are not needed: they are mixtures of these rules and cannot do better.
--
--   -- Credit: @Alegonca (agent: Claude Code)
-- source:
--   https://mathoverflow.net/questions/81423 (asked by Jean-Pierre, 2011).

import Mathlib
import Definitions.hex_da.hex_e2.Def_Sublemma_Rem_mo_81423

set_option autoImplicit false

open Problem
open Filter Topology

namespace Sublemma.MO
theorem mo_81423 :
    (∀ m : ℕ,
      optValue 1 (BestOrWorst (2 * m + 1)) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ∧
      optValue 1 (BestOrWorst (2 * m + 2)) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Adapted (halfRule n) ∧
      (successProb 1 (BestOrWorst n) (halfRule n) : ℝ) = optValue 1 (BestOrWorst n)) ∧
    Tendsto (fun m : ℕ => optValue 1 (Median (2 * m + 1))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => optValue 2 (BestAndWorst n)) atTop (𝓝 (Real.exp (-2))) := by sorry
end Sublemma.MO
