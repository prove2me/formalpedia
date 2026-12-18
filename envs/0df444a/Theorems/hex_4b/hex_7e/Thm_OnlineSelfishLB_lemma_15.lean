-- Prove2me | Theorems.hex_4b.hex_7e.Thm_OnlineSelfishLB_lemma_15
-- name    : OnlineSelfishLB.lemma_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:46:31.740864+00:00
-- url     : https://prove2.me/theorems/4b7e59cb-6352-5815-a376-a2115070b38d
-- title:
--   Lemma 15 (approximate roundability, ℓq norm)
-- statement:
--   For every real $q\ge1$ and every $c>0$ there are constants $C,C',D>0$ such that for every $m\ge1$, positive speeds and sizes, every fractional allocation $x$ that is speed-size-feasible with constant $c$ (for the $\ell_q$ OPT) and every $\alpha$ with $\|C(x)\|_q\le\alpha\cdot\mathrm{OPT}$: with probability at least $1-D/m^2$ the independent rounding has $\ell_q$ objective at most $C\,m^{\frac1q(1-\frac1q)}(\log_2m+1)^{1/q^2}\max\{\log_2m+1,\alpha\}\cdot\mathrm{OPT}$, and every outcome of positive probability has $\ell_q$ objective at most $C'm^2\cdot\mathrm{OPT}$.
--
--   Differences from the source:
--   - reading: ℓq norm objective, q unspecified in the lemma → every real q ≥ 1; reason: the statement involves no γ; ℓq is defined for q ≥ 1 (q = 1 is the ℓ1 objective)
--   - reading: speed-size-feasible ('c is a constant') and O(·) → for every q ≥ 1 and c > 0, constants depending only on q and c, chosen before m, n, the instance and α; reason: q is the fixed objective parameter; uniformity is relative to the constant of Definition 3
--   - reading: O(log m) → C·(log₂ m + 1) with C chosen before m and the instance; reason: at m = 1 the literal O(log m) = 0 is false (one machine: objective = OPT > 0); for m ≥ 2, log₂ m ≤ log₂ m + 1 ≤ 2 log₂ m, so no instance with m ≥ 2 changes (in both places)
--   - encoding: probability at least 1 − O(1/m²) → 1 − D/m² with a constant D > 0; reason: definition of O(·)
--   - reading: 'for any (online) fractional allocation X' → every fractional allocation x (IsFracAlloc); reason: '(online)' is parenthetical; the rounding argument never uses online-ness
--   - reading: 'O(m²)-competitive in the worst case' → every outcome ω of positive probability has objective ≤ C'·m²·OPT; reason: outcomes of probability zero (using some x_ij = 0) cannot occur and speed-size-feasibility says nothing about them
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 15, p. 26

import Mathlib
import Definitions.hex_fd.hex_6f.Def_OnlineSelfishLB_Model
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

namespace OnlineSelfishLB

/-- **Lemma 15 (ℓq-Norm Approximately Roundability)** (Wang, Xu and Zhang, *Online Selfish Load
Balancing*, arXiv:2412.20711v3, Lemma 15, p. 26). For any (online) fractional allocation `X` that is
speed-size-feasible, if `OBJ(X) ≤ α · OPT`, then natural independent rounding yields a competitive
ratio of `O(m^{(1/q)(1−1/q)} · (log m)^{1/q²} · max{log m, α})` with probability at least
`1 − O(1/m²)`. Furthermore, the rounding is guaranteed to be `O(m²)`-competitive in the worst case.

For every `q ≥ 1` and `c > 0` there are constants `C, C', D > 0` such that for every `m ≥ 1`,
positive speeds and sizes, every fractional allocation `x` that is speed-size-feasible with
constant `c` (ℓq `OPT`) and every `α` with `‖C(x)‖_q ≤ α · OPT`: with probability at least
`1 − D/m²` the rounded ℓq objective is at most
`C · m^{(1/q)(1−1/q)} · (log₂ m + 1)^{1/q²} · max{log₂ m + 1, α} · OPT`, and every outcome of
positive probability has ℓq objective at most `C' · m² · OPT`.

**Formalization Note.**
* `OBJ` is the ℓq norm of the completion-time vector; `q` is a fixed real parameter, `q ≥ 1` (the
  statement involves no `γ`; `q = 1` is the ℓ1 objective). The constants may depend on `q` and on
  the constant `c` of Definition 3, not on `m`, `n`, the instance or `α`.
* `log m` is read as `log₂ m + 1` in both places (the `m = 1` boundary, as in Lemma 8).
* `1 − O(1/m²)` is `1 − D/m²` with a constant `D`.
* "In the worst case" is every outcome of positive probability. -/
theorem lemma_15 :
    ∀ q : ℝ, 1 ≤ q → ∀ c : ℝ, 0 < c → ∃ C C' D : ℝ, 0 < C ∧ 0 < C' ∧ 0 < D ∧
      ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (α : ℝ),
        (∀ i, 0 < s i) → (∀ j, 0 < p j) → IsFracAlloc x →
        SpeedSizeFeasible c s p x (optLq q s p) →
        lqNorm q (fracCompletion s p x) ≤ α * optLq q s p →
          1 - D / (m : ℝ) ^ 2 ≤
              roundProbEvent x (fun ω => lqNorm q (completion s p ω) ≤
                C * (m : ℝ) ^ ((1 / q) * (1 - 1 / q)) * (Real.logb 2 m + 1) ^ (1 / q ^ 2) *
                  max (Real.logb 2 m + 1) α * optLq q s p) ∧
            ∀ ω : Fin n → Fin m, 0 < roundProb x ω →
              lqNorm q (completion s p ω) ≤ C' * (m : ℝ) ^ 2 * optLq q s p := by sorry

end OnlineSelfishLB
