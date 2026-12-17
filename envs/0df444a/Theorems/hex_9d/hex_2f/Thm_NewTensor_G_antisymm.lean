-- Prove2me | Theorems.hex_9d.hex_2f.Thm_NewTensor_G_antisymm
-- name    : NewTensor.G_antisymm
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:08:01.952493+00:00
-- url     : https://prove2.me/theorems/9d2f7d37-4ed3-534a-9a66-09ddc1797cb5
-- title:
--   G is antisymmetric in the first two indices
-- statement:
--   G is antisymmetric in alpha and beta: G_{alpha beta gamma} = -G_{beta alpha gamma}, immediate from the definition.
-- source:
--   https://assumptionsofphysics.org/problems/003-NewTensor

import Mathlib
import Definitions.hex_04.hex_a9.Def_NewTensor_Defs

namespace NewTensor
theorem G_antisymm (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α β γ : Fin n) (x : Fin n → ℝ) :
    G n g α β γ x = -G n g β α γ x := by sorry
end NewTensor
