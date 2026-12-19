-- Prove2me | Theorems.hex_9f.hex_15.Thm_OnlineSelfishLB_lemma_10
-- name    : OnlineSelfishLB.lemma_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:59:50.917808+00:00
-- url     : https://prove2.me/theorems/9f1518d7-46ef-55cc-8b85-bff842f3f0f8
-- title:
--   Lemma 10: Algorithm 1's fractional makespan is O(log m)·OPT
-- statement:
--   There is an absolute constant $C>0$ such that for every $m\ge1$, positive speeds $s$ and positive sizes $p$, the fractional makespan $\max_i\sum_jx_{ij}p_j/s_i$ of Algorithm 1 is at most $C(\log_2m+1)\cdot\mathrm{OPT}$.
--
--   Differences from the source:
--   - reading: O(log m) → C·(log₂ m + 1) with C chosen before m and the instance; reason: at m = 1 the literal O(log m) = 0 is false (one machine: objective = OPT > 0); for m ≥ 2, log₂ m ≤ log₂ m + 1 ≤ 2 log₂ m, so no instance with m ≥ 2 changes (Lemma 10)
--   - encoding: speeds of OBJ(X) and reported speeds → both the true speeds s; reason: competitive analysis assumes truthful reports (p. 14)
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 10, p. 16

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

namespace OnlineSelfishLB

/-- **Lemma 10** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3,
Lemma 10, p. 16). The fractional solution `X` returned by Algorithm 1 has
`OBJ(X) ≤ O(log m) · OPT`.

There is an absolute constant `C > 0` such that on every instance (`m ≥ 1`, positive speeds and
sizes) the fractional makespan of Algorithm 1 is at most `C · (log₂ m + 1) · OPT`.

**Formalization Note.** `OBJ(X)` is the makespan of the fractional completion times
`∑_j x_ij p_j / s_i` with the true (= reported) speeds. `O(log m)` is read as `C · (log₂ m + 1)`
with `C` absolute: at `m = 1` the literal `O(log m) = 0` would be false (one machine has fractional
makespan `OPT > 0`), and for `m ≥ 2`, `log₂ m + 1 ≤ 2 log₂ m`. -/
theorem lemma_10 :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ),
      (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        makespan (fracCompletion s p (alg1X s p)) ≤
          C * (Real.logb 2 m + 1) * optMakespan s p := by sorry

end OnlineSelfishLB
