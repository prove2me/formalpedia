-- Prove2me | Theorems.hex_82.hex_65.Thm_Ma2026_phi_half
-- name    : Ma2026.phi_half
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:20:27.842551+00:00
-- url     : https://prove2.me/theorems/82654e30-70ab-5d34-8b01-f0043556c814
-- title:
--   Phi_J(D) dominates D/2 for every positive semidefinite D
-- statement:
--   For every real matrix J and real positive semidefinite D, Phi_J(D) - D/2 = J^T D J / 2 is positive semidefinite.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Proof of Theorem 5

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem phi_half {k : Type*} [Fintype k] (J D : Matrix k k ℝ) (hD : D.PosSemidef) :
    (Phi J D - (1 / 2 : ℝ) • D).PosSemidef := by
  sorry

end Ma2026
