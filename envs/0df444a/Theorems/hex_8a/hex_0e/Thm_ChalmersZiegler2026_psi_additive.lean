-- Prove2me | Theorems.hex_8a.hex_0e.Thm_ChalmersZiegler2026_psi_additive
-- name    : ChalmersZiegler2026.psi_additive
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:29:40.460584+00:00
-- url     : https://prove2.me/theorems/8a0e9072-c588-5336-9ac6-063106e748f3
-- title:
--   Psi_v is additive in w
-- statement:
--   In characteristic 2, J((w1 + w2)^2 + v (w1 + w2)) = J(w1^2 + v w1) + J(w2^2 + v w2).
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Section 4

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem psi_additive {D E : Type*} [Field D] [CharP D 2] [AddCommGroup E] (J : D →+ E)
    (v w₁ w₂ : D) : psiMap J v (w₁ + w₂) = psiMap J v w₁ + psiMap J v w₂ := by
  sorry

end ChalmersZiegler2026
