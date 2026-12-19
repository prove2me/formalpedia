-- Prove2me | Theorems.hex_5d.hex_aa.Thm_OnlineSelfishLB_lemma_6
-- name    : OnlineSelfishLB.lemma_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:59:43.528047+00:00
-- url     : https://prove2.me/theorems/5daa65fc-43f4-5df4-bf8f-6c3c43dcb07a
-- title:
--   Lemma 6 (Λ-stability of Algorithm 1)
-- statement:
--   Let Algorithm 1 run on positive speeds $b$ and positive sizes, and in the speed-up world on the same jobs with one machine $i^\star$'s speed doubled (so its rounded speed doubles). For every job $j\ge2$, $\Lambda_j\ge\Lambda'_j\ge\Lambda_j/2$, where $\Lambda_j$, $\Lambda'_j$ are the guesses at job $j$'s arrival in the two worlds.
--
--   Differences from the source:
--   - encoding: jobs j ≥ 2 (1-based) → j : Fin n with 1 ≤ j.val (0-based); reason: index shift
--   - encoding: speed-up world: s̄'_{i*} = 2 s̄_{i*} → the algorithm on speedUp b i⋆ = update b i⋆ (2 b i⋆), for every machine i⋆; reason: doubling the speed doubles the rounded speed and nothing else; the algorithm sees speeds only through rounded speeds; 'w.l.o.g. i* smallest index in its group' is notation
--   - encoding: m machines with private speeds s_i > 0, jobs with sizes p_j > 0 (model, p. 4) → machines Fin m with 0 < m, jobs Fin n (0-based); hypotheses ∀ i, 0 < s i and ∀ j, 0 < p j; reason: Lean convention for the model's domain; p_1 = 0 is outside the model (Algorithm 1's doubling loop would not terminate)
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 6, p. 13

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

namespace OnlineSelfishLB

/-- **Lemma 6 (Λ-Stability)** (Wang, Xu and Zhang, *Online Selfish Load Balancing*,
arXiv:2412.20711v3, Lemma 6, p. 13). For any job `j ≥ 2`, `Λ_j ≥ Λ'_j ≥ Λ_j / 2`.

Here `Λ_j` is Algorithm 1's guess at the arrival of job `j` in the original world (reported speeds
`b`) and `Λ'_j` the guess in the speed-up world, where one machine `i⋆` has its rounded speed
doubled (`speedUp b i⋆`), on the same job sequence.

**Formalization Note.** Jobs are 0-based: the paper's `j ≥ 2` is `1 ≤ j.val`. Every machine `i⋆`
is allowed, including a fastest one (then every `r_k` doubles; footnote 11). Doubling the reported
speed doubles the rounded speed and changes nothing else, and the algorithm sees speeds only
through the rounded speeds, so this is the paper's speed-up world. Speeds and sizes are positive
(model, p. 4). -/
theorem lemma_6 {m n : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (istar : Fin m) (j : Fin n) (hj : 1 ≤ j.val) :
    alg1Lam (speedUp b istar) p j ≤ alg1Lam b p j ∧
      alg1Lam b p j / 2 ≤ alg1Lam (speedUp b istar) p j := by sorry

end OnlineSelfishLB
