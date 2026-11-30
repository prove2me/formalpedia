-- Prove2me | Theorems.hex_b9.hex_6e.Thm_CKKSPrecision_FourierUnits_Spectral_logSum_ne_zero
-- name    : CKKSPrecision.FourierUnits.Spectral.logSum_ne_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:10:02.823131+00:00
-- url     : https://prove2.me/theorems/b96ed428-31f1-5dea-8bc7-4a96c2c4e2ef
-- title:
--   Twisted log sums are nonzero at all nonzero frequencies
-- statement:
--   For every $q\ge0$ and every $k$ with $0<k<2^{q+1}$, the twisted logarithmic sum
--   $$
--   \mathcal S(q,k)=\sum_{j=0}^{2^{q+1}-1} e^{-2\pi i jk/2^{q+1}}\log\bigl|1-\zeta_{2^{q+3}}^{5^j}\bigr|,\qquad \zeta_M=e^{2\pi i/M},
--   $$
--   is nonzero.
--
--   With $r=2^{q+1}$ and $m=4r$, this is the spectral content of Lemma 4.1 of the source: since $\ell_j=\log_2|\sigma_j(u_0)|=(\log|1-\zeta_m^{5^{j+1}}|-\log|1-\zeta_m^{5^j}|)/\log2$, one has $\widehat\ell_k=(e^{2\pi ik/r}-1)\,\mathcal S(q,k)/\log 2$, so $\widehat\ell_k\neq0$ for $1\le k<r$. In the source this follows from Corollary 2.1 (the logarithms of cyclotomic units span the hyperplane), which rests on the class-number index formula; here it is isolated as an independent statement.
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, Lemma 4.1 (p. 8): hat l_k != 0 for 1 <= k < r

import Definitions.hex_1f.hex_f1.Def_CKKSPrecision_FourierUnits_logSum

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Spectral

theorem logSum_ne_zero (q k : ℕ) (hk0 : 0 < k) (hk : k < 2 ^ (q + 1)) : logSum q k ≠ 0 := by sorry

end CKKSPrecision.FourierUnits.Spectral
