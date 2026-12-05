-- Prove2me | Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit
-- name    : WeilConjectures.TraceFormula.Glue.conj_eq_of_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:55.615154+00:00
-- url     : https://prove2.me/theorems/c5b91fb3-0b8a-5e28-b308-8d855f6df5a4
-- title:
--   A conjugate transformation is determined by the units
-- statement:
--   For adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ and transformations $\alpha:L_2\to L_1$, $\beta:R_1\to R_2$ with $\eta_2\cdot R_2\alpha=\eta_1\cdot\beta L_1$, the conjugate of $\alpha$ is $\beta$.
-- source:
--   Mac Lane, Categories for the Working Mathematician, IV.7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category C] [Category D]

theorem WeilConjectures.TraceFormula.Glue.conj_eq_of_unit {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂)
    (h : ∀ c, adj₂.unit.app c ≫ R₂.map (α.app c) = adj₁.unit.app c ≫ β.app (L₁.obj c)) :
    conjugateEquiv adj₁ adj₂ α = β := by sorry
