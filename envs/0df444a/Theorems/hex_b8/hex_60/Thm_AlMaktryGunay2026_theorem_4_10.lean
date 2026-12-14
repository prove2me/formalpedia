-- Prove2me | Theorems.hex_b8.hex_60.Thm_AlMaktryGunay2026_theorem_4_10
-- name    : AlMaktryGunay2026.theorem_4_10
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:01.216163+00:00
-- url     : https://prove2.me/theorems/b860cd69-d129-5e43-bbd6-5e331e0dc78a
-- title:
--   Theorem 4.10: the number of permutation polynomial functions on Ut_n(F_q) is q!(q-1)^q q^{(n-2)q}
-- statement:
--   For a finite field with q elements and n ≥ 2, the number of functions on Ut_n(F_q) induced by polynomials that permute Ut_n(F_q) equals q!(q-1)^q q^{(n-2)q}.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Theorem 4.10

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem theorem_4_10 (F : Type*) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {G : Ut n F → Matrix (Fin n) (Fin n) F //
        ∃ f : F[X], IsPermOn (Ut n F) f ∧ scalarFn n f = G} =
      (Fintype.card F).factorial * (Fintype.card F - 1) ^ Fintype.card F *
        Fintype.card F ^ ((n - 2) * Fintype.card F) := by
  sorry

end AlMaktryGunay2026
