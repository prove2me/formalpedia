-- Prove2me | Theorems.hex_d5.hex_91.Thm_WeilConjectures_TraceFormula_Finiteness_eq_of_idem_residue
-- name    : WeilConjectures.TraceFormula.Finiteness.eq_of_idem_residue
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:58:09.202235+00:00
-- url     : https://prove2.me/theorems/d591bbcb-eda8-5c2f-82e4-6c838b125a94
-- title:
--   Idempotents are determined by their residues
-- statement:
--   On a scheme $Y$, two idempotent global sections with the same image in every residue field are equal.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct
open WeilConjectures.Etale WeilConjectures.Etale.Torsor
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}}

theorem WeilConjectures.TraceFormula.Finiteness.eq_of_idem_residue {e₁ e₂ : Γ(Y, ⊤)} (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    (h : ∀ y, resid y e₁ = resid y e₂) : e₁ = e₂ := by sorry
