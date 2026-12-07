-- Prove2me | Theorems.hex_b2.hex_6c.Thm_CityOLDC_lemma1
-- name    : CityOLDC.lemma1
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:54.16067+00:00
-- url     : https://prove2.me/theorems/b26c8437-203f-543f-940c-30c0fa8734f1
-- title:
--   CHR17 Lemma 1: 2s-wise independent vectors with equal marginals are close
-- statement:
--   Let $\mu,\nu$ be $2s$-wise independent distributions on $\alpha^k$ ($s\ge1$) with equal one-coordinate marginals, and suppose $\Pr_\mu[X_i=\star_i]\ge1-\varepsilon$ for all $i$. Then $d_{TV}(\mu,\nu)\le(k\varepsilon)^s+k^{2s-1}\varepsilon^{s-1}$ and $d_{TV}(\mu,\nu)\le2k^{2s-1}\varepsilon^{s-1}$.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; CHR17 Lemma 1 (with $t=2s$)

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **CHR17 Lemma 1** (with `t = 2s`). Let `X̄, Ȳ` be `2s`-wise independent random
variables on `αᵏ` with the same marginals, such that each coordinate `i` equals a value
`star i` with probability `≥ 1 - ε`. Then
`d_TV(X̄, Ȳ) ≤ (kε)^s + k^(2s-1) ε^(s-1)` and `d_TV(X̄, Ȳ) ≤ 2 k^(2s-1) ε^(s-1)`. -/
theorem lemma1 (k s : ℕ) (hs : 1 ≤ s) {α : Type} [Fintype α] [DecidableEq α]
    (μ ν : (Fin k → α) → ℝ) (hμ : IsDist μ) (hν : IsDist ν)
    (hiμ : TWise μ (2 * s)) (hiν : TWise ν (2 * s))
    (hm : ∀ i a, marg μ i a = marg ν i a) (star : Fin k → α) (ε : ℝ)
    (hε : ∀ i, 1 - ε ≤ marg μ i (star i)) :
    dTV μ ν ≤ ((k : ℝ) * ε) ^ s + (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) ∧
      dTV μ ν ≤ 2 * (k : ℝ) ^ (2 * s - 1) * ε ^ (s - 1) := by
  sorry

end CityOLDC
