-- Prove2me | Theorems.hex_51.hex_06.Thm_IDPDilation_lcm_Icc_le_sixteen_pow
-- name    : IDPDilation.lcm_Icc_le_sixteen_pow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:19.205035+00:00
-- url     : https://prove2.me/theorems/51061109-58cc-5ed4-b3e5-aafefa8cf7cc
-- title:
--   $\mathrm{lcm}(1,2,\dots,K)\le 16^K$
-- statement:
--   For every natural number $K$,
--
--   $$\mathrm{lcm}(1,2,\dots,K)\le 16^{K}.$$
--
--   Here $\mathrm{lcm}$ of the empty range, for $K=0$, is $1$. This is an explicit, non-asymptotic form of the Chebyshev-type estimate $\mathrm{lcm}(1,\dots,K)=2^{O(K)}$. It bounds the dilation factors $K\cdot\mathrm{lcm}(1,\dots,K)$ that make one-row systems with entries in $[1,K]$ have the integer decomposition property. These factors control the period $M$ in the periodic convexity of value functions of $n$-fold integer programs.
--
--   **Formalization Note** $\mathrm{lcm}(1,\dots,K)$ is written `(Finset.Icc 1 K).lcm id`, which is Mathlib's `Nat.lcmUpto K`.
-- source:
--   K. Ligthart, arXiv 2606.30330, p. 8 (proof of Lemma 8): 'we may bound lcm{1, 2, ..., N} = 2^{Θ(N)} [40]'; this is an explicit form of the upper bound 2^{O(N)}, with constant 16 = 4^2 coming from primorial(K) ≤ 4^K.

import Mathlib

namespace IDPDilation

theorem lcm_Icc_le_sixteen_pow (K : ℕ) : (Finset.Icc 1 K).lcm id ≤ 16 ^ K := by sorry

end IDPDilation
