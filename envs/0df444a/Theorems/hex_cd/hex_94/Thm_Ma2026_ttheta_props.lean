-- Prove2me | Theorems.hex_cd.hex_94.Thm_Ma2026_ttheta_props
-- name    : Ma2026.ttheta_props
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:02:14.173495+00:00
-- url     : https://prove2.me/theorems/cd94e118-e0a2-5b14-9a37-a68ee3df96e0
-- title:
--   The rotation block T_theta is orthogonal, anticommutes with Omega_2, and squares to diag(rot theta, rot(-theta))
-- statement:
--   For every theta, the explicit 4x4 matrix T_theta of Theorem 6 satisfies T T^T = I, T Omega_2 = -Omega_2 T, and T^2 = diag(rot theta, rot(-theta)) where rot theta = [[cos, sin], [-sin, cos]] = exp(theta J0).
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Theorem 6 (thm-explicit), equation (eq-angle)

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem ttheta_props (θ : ℝ) :
    Ttheta θ * (Ttheta θ)ᵀ = 1 ∧ Ttheta θ * Omega4 = -(Omega4 * Ttheta θ) ∧
    Ttheta θ * Ttheta θ =
      !![Real.cos θ, Real.sin θ, 0, 0; -Real.sin θ, Real.cos θ, 0, 0;
         0, 0, Real.cos θ, -Real.sin θ; 0, 0, Real.sin θ, Real.cos θ] := by
  sorry

end Ma2026
