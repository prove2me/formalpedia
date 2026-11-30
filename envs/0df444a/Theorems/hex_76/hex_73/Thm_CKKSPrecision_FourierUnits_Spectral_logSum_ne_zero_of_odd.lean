-- Prove2me | Theorems.hex_76.hex_73.Thm_CKKSPrecision_FourierUnits_Spectral_logSum_ne_zero_of_odd
-- name    : CKKSPrecision.FourierUnits.Spectral.logSum_ne_zero_of_odd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:10:01.996105+00:00
-- url     : https://prove2.me/theorems/76739878-9d98-5d50-b69a-c51364e73e00
-- title:
--   Twisted log sums are nonzero at odd frequencies
-- statement:
--   For every $q\ge0$ and every odd $k$, the twisted logarithmic sum
--   $$
--   \mathcal S(q,k)=\sum_{j=0}^{2^{q+1}-1} e^{-2\pi i jk/2^{q+1}}\log\bigl|1-\zeta_{2^{q+3}}^{5^j}\bigr|,\qquad \zeta_M=e^{2\pi i/M},
--   $$
--   is nonzero.
--
--   For odd $k$ the coefficients $e^{-2\pi ijk/2^{q+1}}$ are the values $\chi(5^j)$ of an even primitive Dirichlet character $\chi$ of conductor $2^{q+3}$, and $2\,\mathcal S(q,k)=\sum_{a}\chi(a)\log|1-\zeta^a|$ is, up to the nonzero Gauss sum, $-L(1,\bar\chi)$. The statement is therefore equivalent to the classical nonvanishing $L(1,\chi)\neq0$ for nontrivial Dirichlet characters, the analytic input behind the independence of cyclotomic units (Washington, Introduction to Cyclotomic Fields, Thm. 4.9 and §8.1).
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, Lemma 4.1 (p. 8): hat l_k != 0; analytic input L(1,chi) != 0

import Definitions.hex_1f.hex_f1.Def_CKKSPrecision_FourierUnits_logSum

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Spectral

theorem logSum_ne_zero_of_odd (q k : ℕ) (hk : Odd k) : logSum q k ≠ 0 := by sorry

end CKKSPrecision.FourierUnits.Spectral
