-- Prove2me | Theorems.hex_db.hex_11.Thm_KingmanSubadditive_Ulam_field_lis_upper
-- name    : KingmanSubadditive.Ulam.field_lis_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:52.048614+00:00
-- url     : https://prove2.me/theorems/db11376e-57d8-5ed3-81e8-299c20922056
-- title:
--   Upper bound on the mean chain length of the Bernoulli lattice field
-- statement:
--   Let $0\le p\le1$, $a\ge0$, $C\ge0$, and suppose $\overline l(n)=E\,l(\pi_n)\le a\sqrt n+C$ for every $n$. Then the longest chain $L(\omega)$ of occupied cells of the Bernoulli($p$) field on the $W\times W$ grid satisfies
--   $$E_{W,p}[L(\omega)]\le a\sqrt{pW^2}+C+8p^2W^3+4p^3W^5 .$$
--
--   Here $pW^2$ is the mean number of occupied cells, and the last two terms bound the contribution of configurations in which two occupied cells share a row or a column. Combined with the greedy lower bound, this transfers upper bounds on $E\,l(\pi_n)$ to the lattice field.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8, p. 895 (lower bound via a greedy path; discretised here on a Bernoulli lattice field)

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

namespace KingmanSubadditive.Ulam

theorem field_lis_upper (W : ℕ) (p a C : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (havg : ∀ n : ℕ, avgLis n ≤ a * Real.sqrt n + C) :
    fieldExp W p (fun ω => (fieldLIS ω : ℝ)) ≤
      a * Real.sqrt (p * (W : ℝ) ^ 2) + C + 8 * p ^ 2 * (W : ℝ) ^ 3 + 4 * p ^ 3 * (W : ℝ) ^ 5 := by sorry

end KingmanSubadditive.Ulam
