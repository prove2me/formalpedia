-- Prove2me | Theorems.hex_81.hex_74.Thm_OnlineSelfishLB_lemma_13
-- name    : OnlineSelfishLB.lemma_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:04.457102+00:00
-- url     : https://prove2.me/theorems/8174919b-7b03-5ce2-9f26-f34cbe76dc62
-- title:
--   Lemma 13 (Λ-stability of Algorithm 3)
-- statement:
--   For every real $q>1$: let Algorithm 3 run on positive speeds $b$ and positive sizes, and in the speed-up world with one machine $i^\star$'s speed doubled. For every job $j\ge2$, $\Lambda_j\ge\Lambda'_j\ge\Lambda_j/2$.
--
--   Differences from the source:
--   - reading: Algorithm 3 with γ = q/(q−1) → q a real parameter with 1 < q; reason: Algorithm 3 is defined for 1 < q < ∞ (p. 17; q = 1 is a limit not covered by the algorithm)
--   - encoding: jobs j ≥ 2 (1-based) → j : Fin n with 1 ≤ j.val (0-based); reason: index shift
--   - encoding: speed-up world: s̄'_{i*} = 2 s̄_{i*} → the algorithm on speedUp b i⋆ = update b i⋆ (2 b i⋆), for every machine i⋆; reason: doubling the speed doubles the rounded speed and nothing else; the algorithm sees speeds only through rounded speeds; 'w.l.o.g. i* smallest index in its group' is notation
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 13, p. 26

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

namespace OnlineSelfishLB

/-- **Lemma 13 (Λ-Stability, corresponding to Lemma 6)** (Wang, Xu and Zhang, *Online Selfish Load
Balancing*, arXiv:2412.20711v3, Lemma 13, p. 26). For any job `j ≥ 2`, `Λ_j ≥ Λ'_j ≥ Λ_j / 2`,
for Algorithm 3.

For `1 < q < ∞`: `Λ_j` is Algorithm 3's guess at the arrival of job `j` on reported speeds `b`,
`Λ'_j` the guess when one machine `i⋆` has its rounded speed doubled (`speedUp b i⋆`), on the same
job sequence.

**Formalization Note.** Jobs are 0-based (`1 ≤ j.val` is the paper's `j ≥ 2`). Algorithm 3 is
defined for `1 < q < ∞` (`γ = q/(q−1)`); `q` is a real parameter. Every machine `i⋆` is allowed.
Speeds and sizes are positive. -/
theorem lemma_13 (q : ℝ) (hq : 1 < q) {m n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (istar : Fin m) (j : Fin n) (hj : 1 ≤ j.val) :
    alg3Lam q (speedUp b istar) p j ≤ alg3Lam q b p j ∧
      alg3Lam q b p j / 2 ≤ alg3Lam q (speedUp b istar) p j := by sorry

end OnlineSelfishLB
