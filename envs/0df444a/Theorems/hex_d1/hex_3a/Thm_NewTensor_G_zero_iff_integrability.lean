-- Prove2me | Theorems.hex_d1.hex_3a.Thm_NewTensor_G_zero_iff_integrability
-- name    : NewTensor.G_zero_iff_integrability
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:24:56.491492+00:00
-- url     : https://prove2.me/theorems/d13a21a5-7ee8-517b-a972-8572ce29d84d
-- title:
--   G = 0 iff the integrability condition
-- statement:
--   G_{alpha beta gamma} = 0 iff partial_alpha g_{beta gamma} = partial_beta g_{alpha gamma} (the integrability/symmetry condition on the metric derivatives). Immediate from the definition.
-- source:
--   https://assumptionsofphysics.org/problems/003-NewTensor

import Mathlib
import Definitions.hex_04.hex_a9.Def_NewTensor_Defs

namespace NewTensor
theorem G_zero_iff_integrability (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α β γ : Fin n) (x : Fin n → ℝ) :
    G n g α β γ x = 0 ↔ partialG n g α β γ x = partialG n g β α γ x := by sorry
end NewTensor
