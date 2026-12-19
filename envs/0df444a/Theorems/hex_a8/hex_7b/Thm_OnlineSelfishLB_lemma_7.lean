-- Prove2me | Theorems.hex_a8.hex_7b.Thm_OnlineSelfishLB_lemma_7
-- name    : OnlineSelfishLB.lemma_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:23.704725+00:00
-- url     : https://prove2.me/theorems/a87b0caf-67ee-56ab-bc50-de31d5d31a72
-- title:
--   Lemma 7: rounded Algorithm 1 is O(log m)-competitive w.p. 1 − 1/m² and in expectation
-- statement:
--   There is an absolute constant $C>0$ such that for every $m\ge1$, positive speeds $s$ and positive sizes $p$, the independent rounding $Y$ of Algorithm 1's fractional allocation has makespan at most $C(\log_2m+1)\cdot\mathrm{OPT}$ with probability at least $1-1/m^2$, and $E[\mathrm{OBJ}(Y)]\le C(\log_2m+1)\cdot\mathrm{OPT}$.
--
--   Differences from the source:
--   - reading: O(log m) → C·(log₂ m + 1) with C chosen before m and the instance; reason: at m = 1 the literal O(log m) = 0 is false (one machine: objective = OPT > 0); for m ≥ 2, log₂ m ≤ log₂ m + 1 ≤ 2 log₂ m, so no instance with m ≥ 2 changes (one C for both clauses)
--   - encoding: expected competitive ratio E[OBJ(Y)]/OPT is O(·) → E[OBJ(Y)] ≤ C·(bound)·OPT; reason: same statement multiplied by OPT ≥ 0
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 7, p. 14

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

namespace OnlineSelfishLB

/-- **Lemma 7 (Competitive Ratio)** (Wang, Xu and Zhang, *Online Selfish Load Balancing*,
arXiv:2412.20711v3, Lemma 7, p. 14). With probability at least `1 − 1/m²`, `OBJ(Y) ≤ O(log m) · OPT`.
Further, the expected competitive ratio of `Y` is also `O(log m)`.

`Y` is the independent rounding of Algorithm 1's fractional allocation. There is an absolute
`C > 0` such that on every instance (`m ≥ 1`, positive speeds and sizes) the rounded makespan is
at most `C · (log₂ m + 1) · OPT` with probability at least `1 − 1/m²`, and its expectation is at most
`C · (log₂ m + 1) · OPT`.

**Formalization Note.** `OBJ` is the makespan with the true (= reported) speeds. `O(log m)` is
`C · (log₂ m + 1)` with one absolute `C` for both clauses (the `m = 1` boundary, as in Lemma 10).
The expected competitive ratio is `E[OBJ(Y)] / OPT`, stated as `E[OBJ(Y)] ≤ C (log₂ m + 1) OPT`. -/
theorem lemma_7 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ),
      (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        1 - 1 / (m : ℝ) ^ 2 ≤
            roundProbEvent (alg1X s p) (fun ω => makespan (completion s p ω) ≤
              C * (Real.logb 2 m + 1) * optMakespan s p) ∧
          roundExpect (alg1X s p) (fun ω => makespan (completion s p ω)) ≤
            C * (Real.logb 2 m + 1) * optMakespan s p := by sorry

end OnlineSelfishLB
