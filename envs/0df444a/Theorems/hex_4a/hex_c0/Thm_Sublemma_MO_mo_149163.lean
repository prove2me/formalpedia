-- Prove2me | Theorems.hex_4a.hex_c0.Thm_Sublemma_MO_mo_149163
-- name    : Sublemma.MO.mo_149163
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:09.758492+00:00
-- url     : https://prove2.me/theorems/4ac0442c-d5c1-5cb5-86f8-2bc1aeb6ecbe
-- title:
--   Sublemma.MO.mo_149163
-- statement:
--   Sublemma.MO.mo_149163
-- source:
--   https://mathoverflow.net/questions/149163

import Mathlib
import Definitions.hex_98.hex_bf.Def_Sublemma_Rem_mo_149163

set_option autoImplicit false

open Problem
open scoped Matrix

namespace Sublemma.MO
theorem mo_149163 : ∀ (n T : ℕ) (X : Matrix (Fin n) (Fin T) ℝ), n ≤ T →
    (Xᵀ * X).charpoly = Polynomial.X ^ (T - n) * (X * Xᵀ).charpoly ∧
    ∀ μ : ℝ, 0 < μ →
      ∃ e : spatialModes X μ ≃ₗ[ℝ] temporalModes X μ,
        (∀ v, (e v).val = (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val)) ∧
        (∀ w, (e.symm w).val = (Real.sqrt μ)⁻¹ • (X *ᵥ w.val)) ∧
        ∀ v w, dotProduct (e v).val (e w).val = dotProduct v.val w.val := by sorry
end Sublemma.MO
