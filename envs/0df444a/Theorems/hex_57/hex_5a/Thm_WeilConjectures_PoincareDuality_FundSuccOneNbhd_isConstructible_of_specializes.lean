-- Prove2me | Theorems.hex_57.hex_5a.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_isConstructible_of_specializes
-- name    : WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_of_specializes
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:50.240904+00:00
-- url     : https://prove2.me/theorems/575ae794-dc68-56b1-adac-ed8555777807
-- title:
--   A constructibility criterion by specialization
-- statement:
--   On a noetherian quasi-sober space, a subset which, near each point, is determined by its value along specializations is constructible.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open TopologicalSpace
variable {S : Scheme.{0}}

theorem WeilConjectures.PoincareDuality.FundSuccOneNbhd.isConstructible_of_specializes {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] (T : Set X)
    (hT : ∀ x, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, x ⤳ y → (y ∈ T ↔ x ∈ T)) :
    IsConstructible T := by sorry
