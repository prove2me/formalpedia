-- Prove2me | Theorems.hex_aa.hex_82.Thm_OnlineSelfishLB_lemma_17
-- name    : OnlineSelfishLB.lemma_17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:59:56.186009+00:00
-- url     : https://prove2.me/theorems/aa82185d-55ce-5fc2-a818-f7dbfe1128c1
-- title:
--   Lemma 17: Algorithm 3's fractional ℓq objective is O(log m)·OPT
-- statement:
--   For every real $q>1$ there is $C>0$ such that for every $m\ge1$, positive speeds $s$ and positive sizes $p$, the $\ell_q$ norm of Algorithm 3's fractional completion times is at most $C(\log_2m+1)\cdot\mathrm{OPT}$ ($\ell_q$ OPT).
--
--   Differences from the source:
--   - reading: Algorithm 3 with γ = q/(q−1) → q a real parameter with 1 < q; reason: Algorithm 3 is defined for 1 < q < ∞ (p. 17; q = 1 is a limit not covered by the algorithm)
--   - reading: O(·) in Section 5 → constants chosen after q and before the instance; reason: q is a fixed parameter of the ℓq objective; the brief's reading of O(·) (constant may depend on q)
--   - reading: O(log m) → C·(log₂ m + 1) with C chosen before m and the instance; reason: at m = 1 the literal O(log m) = 0 is false (one machine: objective = OPT > 0); for m ≥ 2, log₂ m ≤ log₂ m + 1 ≤ 2 log₂ m, so no instance with m ≥ 2 changes
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 17, p. 28

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

namespace OnlineSelfishLB

/-- **Lemma 17** (Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3,
Lemma 17, p. 28). The fractional solution `X` returned by Algorithm 3 has
`OBJ(X) ≤ O(log m) · OPT`.

For every `1 < q < ∞` there is `C > 0` such that on every instance (`m ≥ 1`, positive speeds and
sizes) the ℓq norm of Algorithm 3's fractional completion times is at most
`C · (log₂ m + 1) · OPT` (ℓq `OPT`).

**Formalization Note.** `C` may depend on the fixed parameter `q`, not on the instance.
`O(log m)` is `C · (log₂ m + 1)` (the `m = 1` boundary, as in Lemma 10). -/
theorem lemma_17 :
    ∀ q : ℝ, 1 < q → ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m →
      ∀ (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        lqNorm q (fracCompletion s p (alg3X q s p)) ≤
          C * (Real.logb 2 m + 1) * optLq q s p := by sorry

end OnlineSelfishLB
