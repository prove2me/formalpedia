-- Prove2me | Theorems.hex_cb.hex_6b.Thm_LL_LCauchy1201_seventeen_L_norm_disk_le
-- name    : LL_LCauchy1201.seventeen_L_norm_disk_le
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T12:38:23.314472+00:00
-- url     : https://prove2.me/theorems/cb6b8ee1-f2f0-53c3-83c8-1831896f015c
-- title:
--   $|L(w,\chi)|\le 5$ on a disk around the low zero near $1/2+0.391i$, modulus 17
-- statement:
--   Let $q=17$ and let $\chi$ be a primitive Dirichlet character modulo $q$. If $L(\rho_0,\chi)=0$ for some $\rho_0$ with $|\rho_0-(\tfrac12+\tfrac{39131}{100000}i)|<\tfrac1{100}$, then $|L(w,\chi)|\le 5$ for every complex $w$ with $|w-(\tfrac12+\tfrac{39131}{100000}i)|\le \tfrac{101}{100}+\tfrac12$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897, Section 4.6, page 56; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Metric Real

namespace LL_LCauchy1201
variable {q : ℕ} [NeZero q] in
theorem seventeen_L_norm_disk_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 101 / 100 + 1 / 2) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by sorry
end LL_LCauchy1201
