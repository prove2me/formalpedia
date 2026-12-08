-- Prove2me | Theorems.hex_b4.hex_67.Thm_RedundancyFreeHam_eq_53
-- name    : RedundancyFreeHam.eq_53
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:39.313927+00:00
-- url     : https://prove2.me/theorems/b46749cb-f1b1-53d0-b16e-526fcc057798
-- title:
--   Eq. (53): $\log Z_{n,G}=Nb^2/2+K\,\mathrm{MAXCUT}(G)+O(N)$, two-sided, uniformly in cubic $G$
-- statement:
--   For every positive integer $t$, with $K=t^2/2$, there are an integer $b\ge t$ and $n_0\ge16$ such that for every power of four $n\ge n_0$ and every cubic graph $G$ on $N$ vertices (admissible field elements and orientation)
--
--   $$\frac{Nb^2}2+K\,\mathrm{MAXCUT}(G)-2N\le\log Z_{n,G}\le\frac{Nb^2}2+K\,\mathrm{MAXCUT}(G)+(\log B_0+2)N,\qquad\log B_0=16.$$
--
--   The reduction then chooses $t$ large by (51), so that the gap in $K\,\mathrm{MAXCUT}(G)$ between YES and NO instances of gap MAX-CUT exceeds the $O(N)$ error.
--
--   Differences from the source:
--   - generalization: t fixed by (51), (3/2)Kγ > log B_0 + 5 → every positive integer t, with b and n_0 chosen after t; reason: (53) uses only ε_b < 1 and (52), which hold once b and n_0 are chosen after t; the paper's t is one instance
--   - generalization: a proper 4-colouring of G with a distinct nonzero field element per colour → any nonzero field elements α_v with α_u ≠ α_v on adjacent vertices (any number of distinct values); reason: Appendix C (p. 35) uses only that adjacent blocks carry different nonzero elements (α_u + α_v ≠ 0); every 4-colouring assignment is such a choice
-- source:
--   arXiv:2610.03697v1, Eq. (53) (Section IV F 5, two-sided bound), p. 16 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Eqs. (51)-(53), p. 16)

import Mathlib
import Definitions.hex_27.hex_db.Def_RedundancyFreeHam_Glass

namespace RedundancyFreeHam

/-- **Two-sided bound** (arXiv:2610.03697v1, Eqs. (51)–(53), p. 16). For every positive integer
`t` (`K = t²/2`) there are an integer `b ≥ t` and `n_0 ≥ 16` such that for every power of four
`n ≥ n_0` and every cubic graph `G` on `N` vertices (admissible field elements and orientation)
`Nb²/2 + K MAXCUT(G) − 2N ≤ log Z_{n,G} ≤ Nb²/2 + K MAXCUT(G) + (log B_0 + 2)N`, `log B_0 = 16`. -/
theorem eq_53 (t : ℕ) (ht : 0 < t) :
    ∃ b : ℕ, t ≤ b ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧ ∀ s : ℕ, n₀ ≤ 4 ^ s →
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (α : Fin N → GF s) (ori : Fin N → Fin N → Bool),
        IsCubic G → GlassAdmissible G α ori →
        (N : ℝ) * (b : ℝ) ^ 2 / 2 + (t : ℝ) ^ 2 / 2 * maxCut G - 2 * N ≤
            Real.log (glassZ s t b G α ori) ∧
          Real.log (glassZ s t b G α ori) ≤
            (N : ℝ) * (b : ℝ) ^ 2 / 2 + (t : ℝ) ^ 2 / 2 * maxCut G + (16 + 2) * N := by sorry

end RedundancyFreeHam
