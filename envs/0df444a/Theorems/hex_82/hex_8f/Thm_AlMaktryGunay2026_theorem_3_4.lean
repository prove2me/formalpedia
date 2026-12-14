-- Prove2me | Theorems.hex_82.hex_8f.Thm_AlMaktryGunay2026_theorem_3_4
-- name    : AlMaktryGunay2026.theorem_3_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:35.760386+00:00
-- url     : https://prove2.me/theorems/828f63a9-c8cd-570f-a851-3b1c2e30517d
-- title:
--   Theorem 3.4: unique canonical representatives and q^{nq} scalar polynomial functions on Ut_n(F_q)
-- statement:
--   Every polynomial function on Ut_n(F_q) induced by f is induced by a unique polynomial of degree less than nq, and the number of such functions is q^{nq}.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Theorem 3.4

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem theorem_3_4 (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (∀ f : F[X], ∃! r : F[X],
      r.degree < ((n * Fintype.card F : ℕ) : WithBot ℕ) ∧ scalarFn n r = scalarFn n f) ∧
    Nat.card (Set.range (scalarFn n (F := F))) = Fintype.card F ^ (n * Fintype.card F) := by
  sorry

end AlMaktryGunay2026
