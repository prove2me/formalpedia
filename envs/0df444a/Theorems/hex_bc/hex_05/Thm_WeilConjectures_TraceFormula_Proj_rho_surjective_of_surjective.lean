-- Prove2me | Theorems.hex_bc.hex_05.Thm_WeilConjectures_TraceFormula_Proj_rho_surjective_of_surjective
-- name    : WeilConjectures.TraceFormula.Proj.rho_surjective_of_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:48.239694+00:00
-- url     : https://prove2.me/theorems/bc0534d0-e134-536c-b2df-a7fc0915dc28
-- title:
--   Strict henselizations under a closed immersion of spectra
-- statement:
--   For a surjective ring map $\varphi$, the induced map `rho` of strict henselizations at $z$ along $\operatorname{Spec}\varphi$ is surjective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {R R₀ : CommRingCat.{0}} (φ : R ⟶ R₀) (hφ : Function.Surjective φ.hom)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Spec R₀)
include hφ

theorem WeilConjectures.TraceFormula.Proj.rho_surjective_of_surjective : Function.Surjective (rho (Spec.map φ) z) := by sorry
