-- Prove2me | Theorems.hex_75.hex_e8.Thm_FranklKupavskii2022_EMC_lpBound_le_large
-- name    : FranklKupavskii2022.EMC.lpBound_le_large
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:10.861135+00:00
-- url     : https://prove2.me/theorems/75e812b5-9ae0-5688-a7a0-4b81a80929b8
-- title:
--   Asymptotic bound $B(K)\le 0.399$ for $K\ge151$
-- statement:
--   For every integer $K\ge151$,
--   $$B(K)\le\frac{399}{1000},$$
--   where $B(K)=\frac34\bigl(1-(1-\frac1{c_1K})^K\bigr)+\sum_{i=4}^{K}\frac{i-3}{4i}\rho^{i+1}\frac{K(K-1)\cdots(K-i+1)\,i^{i+1}}{(i+1)!\,c_1^iK^i}\bigl(1-\frac{i+1}{c_2K}\bigr)^{K-i}$ with $c_1=\frac{4997}{3000}$, $c_2=\frac53$, $\rho=\frac{2001}{2000}$.
--
--   As $K\to\infty$ the $i$-th term tends to $\frac{i-3}{4i}\rho^{i+1}\frac{i^{i+1}}{(i+1)!c_1^i}e^{-(i+1)/c_2}$ and the first term to $\frac34(1-e^{-1/c_1})$; the limit of $B(K)$ is about $0.3967$. This statement plays the role of the stability argument for $k>2\cdot10^4$ in the paper's appendix.
--
--   **Formalization Note.** $B(K)$ is the platform definition `lpBound K`.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Appendix §10.2, the stability argument for large k (pp. 26–27)

import Mathlib
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP

namespace FranklKupavskii2022.EMC

theorem lpBound_le_large : ∀ K : ℕ, 151 ≤ K → lpBound K ≤ 399 / 1000 := by sorry

end FranklKupavskii2022.EMC
