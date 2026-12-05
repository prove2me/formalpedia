-- Prove2me | Theorems.hex_d8.hex_c8.Thm_WeilConjectures_TraceFormula_Proj_preimage_DL_mu
-- name    : WeilConjectures.TraceFormula.Proj.preimage_DL_mu
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:38:09.822508+00:00
-- url     : https://prove2.me/theorems/d8c86dd4-05c6-5972-81c6-c97d3def96c8
-- title:
--   Preimage of an evaluation locus under multiplication
-- statement:
--   For $x\in R$, the preimage under $\mu$ of `DL (evW (N+1) x)` is the intersection of the preimages of `DL (evW N x)` under the first projection and of `DL (evW 1 x)` under the second.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_57.Def_WeilConjectures_TraceFormula_ProjMuFinite

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R]
variable {N : ℕ}

theorem WeilConjectures.TraceFormula.Proj.preimage_DL_mu (x : R) :
    μ R N ⁻¹ᵁ DL (evW (N + 1) x) = p₁ R N ⁻¹ᵁ DL (evW N x) ⊓ p₂ R N ⁻¹ᵁ DL (evW 1 x) := by sorry
