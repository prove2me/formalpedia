-- Prove2me | Theorems.hex_d3.hex_65.Thm_OnlineSelfishLB_lemma_14
-- name    : OnlineSelfishLB.lemma_14
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:05.233484+00:00
-- url     : https://prove2.me/theorems/d36593a4-6f0a-51a9-8ae0-464ca59d73cc
-- title:
--   Lemma 14: rounded Algorithm 3 is O(m^{(1/q)(1−1/q)}(log m)^{1+1/q²})-competitive w.p. 1 − 1/m² and in expectation
-- statement:
--   For every real $q>1$ there is $C>0$ such that for every $m\ge1$, positive speeds $s$ and positive sizes $p$, the independent rounding $Y$ of Algorithm 3's fractional allocation satisfies $\|C(Y)\|_q\le C\,m^{\frac1q(1-\frac1q)}(\log_2m+1)^{1+1/q^2}\cdot\mathrm{OPT}$ with probability at least $1-1/m^2$, and $E\|C(Y)\|_q$ is at most the same bound.
--
--   Differences from the source:
--   - reading: Algorithm 3 with γ = q/(q−1) → q a real parameter with 1 < q; reason: Algorithm 3 is defined for 1 < q < ∞ (p. 17; q = 1 is a limit not covered by the algorithm)
--   - reading: O(·) in Section 5 → constants chosen after q and before the instance; reason: q is a fixed parameter of the ℓq objective; the brief's reading of O(·) (constant may depend on q)
--   - reading: O(log m) → C·(log₂ m + 1) with C chosen before m and the instance; reason: at m = 1 the literal O(log m) = 0 is false (one machine: objective = OPT > 0); for m ≥ 2, log₂ m ≤ log₂ m + 1 ≤ 2 log₂ m, so no instance with m ≥ 2 changes (one C for both clauses)
--   - encoding: expected competitive ratio E[OBJ(Y)]/OPT is O(·) → E[OBJ(Y)] ≤ C·(bound)·OPT; reason: same statement multiplied by OPT ≥ 0
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 14, p. 26

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

namespace OnlineSelfishLB

/-- **Lemma 14 (Competitive Ratio)** (Wang, Xu and Zhang, *Online Selfish Load Balancing*,
arXiv:2412.20711v3, Lemma 14, p. 26). With probability at least `1 − 1/m²`,
`OBJ(Y) ≤ O(m^{(1/q)(1−1/q)} · (log m)^{1+1/q²}) · OPT`. Further, the expected competitive ratio of
`Y` is also `O(m^{(1/q)(1−1/q)} · (log m)^{1+1/q²})`.

`Y` is the independent rounding of Algorithm 3's fractional allocation. For every `1 < q < ∞` there
is `C > 0` such that on every instance (`m ≥ 1`, positive speeds and sizes), with probability at
least `1 − 1/m²` the rounded ℓq objective is at most
`C · m^{(1/q)(1−1/q)} · (log₂ m + 1)^{1+1/q²} · OPT`, and its expectation is at most the same bound.

**Formalization Note.** `C` may depend on `q`, not on the instance; one `C` serves both clauses.
`log m` is `log₂ m + 1` (the `m = 1` boundary). The probability `1 − 1/m²` is kept as printed
(Lemma 15 gives `1 − O(1/m²)`; enlarging the constant in its Chernoff step gives `1 − 1/m²`). -/
theorem lemma_14 :
    ∀ q : ℝ, 1 < q → ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m →
      ∀ (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        1 - 1 / (m : ℝ) ^ 2 ≤
            roundProbEvent (alg3X q s p) (fun ω => lqNorm q (completion s p ω) ≤
              C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 + 1 / q ^ 2) *
                optLq q s p) ∧
          roundExpect (alg3X q s p) (fun ω => lqNorm q (completion s p ω)) ≤
            C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 + 1 / q ^ 2) *
              optLq q s p := by sorry

end OnlineSelfishLB
