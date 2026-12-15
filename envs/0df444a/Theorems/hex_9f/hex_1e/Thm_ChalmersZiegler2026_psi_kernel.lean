-- Prove2me | Theorems.hex_9f.hex_1e.Thm_ChalmersZiegler2026_psi_kernel
-- name    : ChalmersZiegler2026.psi_kernel
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:29:29.778297+00:00
-- url     : https://prove2.me/theorems/9f1e7d66-fb4d-5f23-86a5-80283783062a
-- title:
--   Kernel of Psi_v in characteristic two
-- statement:
--   In a field D of characteristic 2 and for injective additive J, J(w^2 + v w) = 0 iff w = 0 or w = v.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Section 4

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem psi_kernel {D E : Type*} [Field D] [CharP D 2] [AddCommGroup E] (J : D →+ E)
    (hJ : Function.Injective J) (v w : D) : psiMap J v w = 0 ↔ w = 0 ∨ w = v := by
  sorry

end ChalmersZiegler2026
