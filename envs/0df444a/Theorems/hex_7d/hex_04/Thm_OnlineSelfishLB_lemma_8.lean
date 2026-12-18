-- Prove2me | Theorems.hex_7d.hex_04.Thm_OnlineSelfishLB_lemma_8
-- name    : OnlineSelfishLB.lemma_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:46:13.629908+00:00
-- url     : https://prove2.me/theorems/7d049739-b842-5c17-83b3-cafce0aff1f3
-- title:
--   Lemma 8 (approximate roundability, makespan)
-- statement:
--   For every $c>0$ there are constants $C,C'>0$ such that for every $m\ge1$, positive speeds $s$ and sizes $p$, every fractional allocation $x$ that is speed-size-feasible with constant $c$ (makespan OPT) and every $\alpha$ with $\mathrm{OBJ}(x)\le\alpha\cdot\mathrm{OPT}$: independent rounding gives makespan at most $C\max\{\log_2m+1,\alpha\}\cdot\mathrm{OPT}$ with probability at least $1-1/m^2$, and every outcome of positive probability has makespan at most $C'm^2\cdot\mathrm{OPT}$.
--
--   Differences from the source:
--   - reading: speed-size-feasible ('c is a constant') and O(·) → for every c > 0 there are constants (depending only on c) chosen before m, n, the instance and α; reason: the O(·) of the rounding lemma can only be uniform given the constant of Definition 3
--   - reading: O(log m) → C·(log₂ m + 1) with C chosen before m and the instance; reason: at m = 1 the literal O(log m) = 0 is false (one machine: objective = OPT > 0); for m ≥ 2, log₂ m ≤ log₂ m + 1 ≤ 2 log₂ m, so no instance with m ≥ 2 changes
--   - reading: 'for any (online) fractional allocation X' → every fractional allocation x (IsFracAlloc); reason: '(online)' is parenthetical; the rounding argument never uses online-ness
--   - reading: 'O(m²)-competitive in the worst case' → every outcome ω of positive probability has objective ≤ C'·m²·OPT; reason: outcomes of probability zero (using some x_ij = 0) cannot occur and speed-size-feasibility says nothing about them
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 8, p. 14

import Mathlib
import Definitions.hex_fd.hex_6f.Def_OnlineSelfishLB_Model
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

namespace OnlineSelfishLB

/-- **Lemma 8 (Approximately Roundability)** (Wang, Xu and Zhang, *Online Selfish Load Balancing*,
arXiv:2412.20711v3, Lemma 8, p. 14). For any (online) fractional allocation `X` that is
speed-size-feasible, if `OBJ(X) ≤ α · OPT`, then the natural independent rounding yields a
competitive ratio of `O(max{log m, α})` with probability at least `1 − 1/m²`. Furthermore, the
rounding is guaranteed to be `O(m²)`-competitive in the worst case.

For every `c > 0` there are constants `C, C' > 0` such that for every `m ≥ 1`, positive speeds and
sizes, every fractional allocation `x` that is speed-size-feasible with constant `c` (makespan
`OPT`) and every `α` with `OBJ(x) ≤ α · OPT`: with probability at least `1 − 1/m²` the rounded
makespan is at most `C · max{log₂ m + 1, α} · OPT`, and every outcome of positive probability has
makespan at most `C' · m² · OPT`.

**Formalization Note.**
* `OBJ` is the makespan; the rounding is independent (`roundProb x ω = ∏_j x (ω j) j`).
* The `O(·)` constants are quantified after `c` (they may depend on the constant of Definition 3)
  and before `m`, `n`, the instance and `α`.
* `log m` is read as `log₂ m + 1`: `O(max{log m, α})` read literally is `O(α)` at `m = 1`, and
  `log₂ m + 1 ≤ 2 log₂ m` for `m ≥ 2`, so no instance with `m ≥ 2` changes.
* "In the worst case" is every outcome the rounding can produce, i.e. of positive probability
  (an outcome using some `x_ij = 0` cannot occur, and speed-size-feasibility says nothing on it).
* The lemma is stated for every fractional allocation (the "(online)" of the statement is
  parenthetical; nothing in the rounding uses online-ness). -/
theorem lemma_8 :
    ∀ c : ℝ, 0 < c → ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (α : ℝ),
        (∀ i, 0 < s i) → (∀ j, 0 < p j) → IsFracAlloc x →
        SpeedSizeFeasible c s p x (optMakespan s p) →
        makespan (fracCompletion s p x) ≤ α * optMakespan s p →
          1 - 1 / (m : ℝ) ^ 2 ≤
              roundProbEvent x (fun ω => makespan (completion s p ω) ≤
                C * max (Real.logb 2 m + 1) α * optMakespan s p) ∧
            ∀ ω : Fin n → Fin m, 0 < roundProb x ω →
              makespan (completion s p ω) ≤ C' * (m : ℝ) ^ 2 * optMakespan s p := by sorry

end OnlineSelfishLB
