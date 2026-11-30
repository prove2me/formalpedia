-- Prove2me | Theorems.hex_8c.hex_57.Thm_FranklKupavskii2022_EMC_lpBound_le_small
-- name    : FranklKupavskii2022.EMC.lpBound_le_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:11.780325+00:00
-- url     : https://prove2.me/theorems/8c57df92-000b-5830-b8ab-0f0a27b7c623
-- title:
--   Numerical bound $B(K)\le 0.399$ for $2\le K\le100$
-- statement:
--   For every integer $K$ with $2\le K\le100$,
--   $$B(K)=\frac34\Bigl(1-\bigl(1-\tfrac1{c_1K}\bigr)^K\Bigr)+\sum_{i=4}^{K}\frac{i-3}{4i}\,\rho^{i+1}\frac{K(K-1)\cdots(K-i+1)\,i^{i+1}}{(i+1)!\,c_1^{\,i}K^{i}}\Bigl(1-\frac{i+1}{c_2K}\Bigr)^{K-i}\le\frac{399}{1000},$$
--   with $c_1=\frac{4997}{3000}$, $c_2=\frac53$, $\rho=\frac{2001}{2000}$.
--
--   This is a finite numerical verification replacing the Mathematica computations of the paper's appendix for small uniformities; every quantity is rational, so the claim is an exact rational inequality for each $K$.
--
--   **Formalization Note.** $B(K)$ is the platform definition `lpBound K`.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Appendix §10.2, items A–B (numerical verification, pp. 25–26)

import Mathlib
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP

namespace FranklKupavskii2022.EMC

theorem lpBound_le_small : ∀ K ∈ Finset.Icc 2 100, lpBound K ≤ 399 / 1000 := by sorry

end FranklKupavskii2022.EMC
