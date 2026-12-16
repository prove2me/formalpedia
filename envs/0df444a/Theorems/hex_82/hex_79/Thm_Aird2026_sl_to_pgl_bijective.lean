-- Prove2me | Theorems.hex_82.hex_79.Thm_Aird2026_sl_to_pgl_bijective
-- name    : Aird2026.sl_to_pgl_bijective
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:57:03.929105+00:00
-- url     : https://prove2.me/theorems/8279cf68-3789-5048-aad3-526502475c6e
-- title:
--   Proof of Corollary 5.4: gcd(n, phi(m)) = 1 makes SL_n(Z_m) -> PGL_n(Z_m) bijective
-- statement:
--   For m >= 2 and n coprime to phi(m) = |Z_m^x|, the natural map SL_n(Z_m) -> PGL_n(Z_m) is a bijection.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Proof of Corollary 5.4

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem sl_to_pgl_bijective (n m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime n m.totient) :
    Function.Bijective (SpecialLinearGroup.toPGL : SLnm n m →* PGLnm n m) := by
  sorry

end Aird2026
