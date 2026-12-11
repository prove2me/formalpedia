-- Prove2me | Theorems.hex_90.hex_b9.Thm_HaoNing2026_fsx_prop22
-- name    : HaoNing2026.fsx_prop22
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T07:22:43.532456+00:00
-- url     : https://prove2.me/theorems/90b935d1-dee4-51cb-a79e-15b3b3b3758f
-- title:
--   Feng-Sun-Xiang, Proposition 2.2: $D_kP_k\ne0$ gives a good permutation
-- statement:
--   Let $Z$ be an abelian group, $a,b\in Z^k$ and $\chi_1,\dots,\chi_k$ characters of $Z$ with values in $\mathbb C$. If $\det(\chi_i(a_\ell))\cdot\operatorname{per}(\chi_i(b_\ell))\ne0$, then some permutation $\sigma$ makes $a_i+b_{\sigma(i)}$ pairwise distinct.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), Section 2, the paragraph after (2.1), citing Feng-Sun-Xiang [4, Proposition 2.2]

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem fsx_prop22 {Z : Type*} [AddCommGroup Z] {k : ℕ} (χ : Fin k → AddChar Z ℂ)
    (a b : Fin k → Z) (h : charDet χ a * charPerm χ b ≠ 0) : HasDistinctSums a b := by sorry

end HaoNing2026
