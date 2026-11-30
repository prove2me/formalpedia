-- Prove2me | Theorems.hex_64.hex_ec.Thm_UnaryParityLifting_Exact_Aux_fourierCoeff_walsh
-- name    : UnaryParityLifting.Exact.Aux.fourierCoeff_walsh
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:14.505056+00:00
-- url     : https://prove2.me/theorems/64ec7c71-4378-4171-8183-9d2404429e34
-- title:
--   Orthonormality of Walsh characters
-- statement:
--   For subsets $S,T\subseteq[n]$, the $T$-th Walsh–Fourier coefficient of the character $\chi_S(z)=(-1)^{\sum_{i\in S}z_i}$ is
--   $$\widehat{\chi_S}(T)=\mathbb E_z[\chi_S(z)\chi_T(z)]=\begin{cases}1,&S=T,\\0,&S\neq T.\end{cases}$$
--   Hence $\|\chi_S\|_1=1$, the fact behind "There are $2^k$ summands, so $\|\mathbf 1_H\|_1=1$" in Lemma 3.8 (p.12).
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.12, proof of Lemma 3.8, Step 1

import Mathlib
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff

namespace UnaryParityLifting.Exact.Aux

theorem fourierCoeff_walsh {n : ℕ} (S T : Finset (Fin n)) :
    FourierEntropyApprox.fourierCoeff (fun z => FourierEntropyApprox.walsh S z) T =
      if S = T then 1 else 0 := by sorry

end UnaryParityLifting.Exact.Aux
