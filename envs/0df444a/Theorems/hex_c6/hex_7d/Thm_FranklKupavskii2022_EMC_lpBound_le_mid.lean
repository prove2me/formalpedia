-- Prove2me | Theorems.hex_c6.hex_7d.Thm_FranklKupavskii2022_EMC_lpBound_le_mid
-- name    : FranklKupavskii2022.EMC.lpBound_le_mid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:10.753119+00:00
-- url     : https://prove2.me/theorems/c67d4db8-5f80-5614-8ea0-2b30a465fa4c
-- title:
--   Numerical bound $B(K)\le 0.399$ for $101\le K\le150$
-- statement:
--   For every integer $K$ with $101\le K\le150$,
--   $$B(K)\le\frac{399}{1000},$$
--   where $B(K)=\frac34\bigl(1-(1-\frac1{c_1K})^K\bigr)+\sum_{i=4}^{K}\frac{i-3}{4i}\rho^{i+1}\frac{K(K-1)\cdots(K-i+1)\,i^{i+1}}{(i+1)!\,c_1^iK^i}\bigl(1-\frac{i+1}{c_2K}\bigr)^{K-i}$ with $c_1=\frac{4997}{3000}$, $c_2=\frac53$, $\rho=\frac{2001}{2000}$.
--
--   This continues the exact rational verification of the dual bound of the layer linear program to moderate uniformities.
--
--   **Formalization Note.** $B(K)$ is the platform definition `lpBound K`.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Appendix §10.2, item B (numerical verification, p. 26)

import Mathlib
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP

namespace FranklKupavskii2022.EMC

theorem lpBound_le_mid : ∀ K ∈ Finset.Icc 101 150, lpBound K ≤ 399 / 1000 := by sorry

end FranklKupavskii2022.EMC
