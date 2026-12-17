-- Prove2me | Theorems.hex_ab.hex_46.Thm_NewTensor_G_eq_christoffel_antisymm
-- name    : NewTensor.G_eq_christoffel_antisymm
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:26:36.274327+00:00
-- url     : https://prove2.me/theorems/ab46d6e5-850f-5603-b920-b497e0703ed4
-- title:
--   Goal — G is the antisymmetric Christoffel part
-- statement:
--   The precise characterization of G_{alpha beta gamma} = partial_alpha g_{beta gamma} - partial_beta g_{alpha gamma}: for a symmetric metric field, G equals Gamma_{beta alpha gamma} - Gamma_{alpha beta gamma}, the antisymmetric part (in the first two indices) of the Christoffel symbol of the first kind. This answers the source's calculation prompt (difference of antisymmetrized covariant and partial derivatives).
-- source:
--   https://assumptionsofphysics.org/problems/003-NewTensor

import Mathlib
import Definitions.hex_04.hex_a9.Def_NewTensor_Defs

namespace NewTensor
theorem G_eq_christoffel_antisymm (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hg : ∀ x, (g x).IsSymm) (α β γ : Fin n) (x : Fin n → ℝ) :
    G n g α β γ x = christoffelFirst n g β α γ x - christoffelFirst n g α β γ x := by sorry
end NewTensor
